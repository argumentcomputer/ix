import IxCCAiur.ZeroCopyCore
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.Blake3Spec
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false

/-! # Certified Backward Soundness of Zero-Copy ByteList -> Bytes::Stream (`IxCCAiur.CompressionZeroCopyProof`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompressionIntrinsicsProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE entryName)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_index_inv evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_array3_inv evalExpr_array8_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_let_tuple2_inv
   evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.TypedGadgets
  (FieldCompatible64 fieldBound64 fieldCompatible64_goldilocks
   evalExpr_call3_inv evalExpr_match_lit_wild_inv)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFns WorldSub
   evalFn_of_worldSub pruneUnreachable_backward world_transformBodies_backward
   map_qualifyExprF map_qualifyArmsF)
open IxCC.AiurBackend.FieldLower
  (FieldOp fieldAddE fieldSubE fieldMulE fieldNegE fieldIsZeroE fieldEqE
   fieldInvVarE fieldInvE fieldDivVarsE fieldDivE fieldOpExpr fieldOpBody
   goldilocksModulus bn254Modulus bls12381Modulus checkFieldsIsZero)
open IxCC.AiurBackend.Blake3Spec
  (hasNoControl no_evalExit_of_noControl evalFn_noControl_inv
   evalExpr_var_eq evalExpr_global_literal_inv evalExpr_project_inv evalExpr_call5_inv
   vecV u64v Stream Blake3LibraryWorld Blake3Contracts
   checkBlake3World blake3LibraryWorld_of_check)
open IxCC.AiurBackend.WitnessIO
  (isValidByteList isValidByteList_ofUInt8List ByteStreamRel KzgInputRel
   WitnessByteContracts WitnessWordContracts StarkIOWorld KzgIOWorld IxVMIOWorld
   checkStarkIOFunctions checkKzgIOFunctions
   starkIOWorld_of_check kzgIOWorld_of_check
   witnessByteContracts_of_blake3 witnessWordContracts_of_blake3
   starkIo_read_byte_stream_sound starkIo_read_channel_sound
   kzgIo_read_stream_sound kzgIo_sized_channel_sound
   ixvmIo_read_claim_sound ixvmIo_read_info_sound
   ixvmIo_read_stream_sound ixvmIo_read_tag_sound
   WitnessChannelKind witnessVarName witnessWrapperBody
   witness_wrapper_sound witness_wrapper_assertOk_sound)
open IxCC.AiurBackend.CompressionIntrinsics

open private rewriteCoreTy_ne_byteStreamEnum byteStreamRel_type dataByteListRel_type pointerFree_tuple_iff pointerFree_construct_iff qualifyName_ne_of_safe qualifyName_eq_qualified_of_noColon qualifyName_eq_self_of_colon qualified_ne_byteStreamEnum isZbsName_zbsByteVar isZbsName_zbsRestVar ne_zbsHasVar_of_not_zbs ne_zbsByteVar_of_not_zbs ne_zbsRestVar_of_not_zbs zbsHasVar_ne_zbsByteVar zbsHasVar_ne_zbsRestVar zbsByteVar_ne_zbsRestVar zbsByteVar_inj zbsRestVar_inj namesNodup_iff_nodup findDataByteListDesc_ctors valHasAbsTy_all_pf matchListWith_map matchListWith_attach constructorName_named_nil qualifyPatF_construct_named from IxCCAiur.ZeroCopyCore

/-! ## Section 7: Certified Backward Soundness of Zero-Copy `ByteList` → `Bytes::Stream` -/

deriving instance ReflBEq, LawfulBEq for WitnessIO.DataByteListDesc

section ZeroCopyByteListBackward

open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv
   evalExprN_let_bind_inv evalExprN_let_wildcard_inv evalExprN_call_inv
   evalExprN_construct_inv evalExprN_store_inv evalExprN_load_inv evalExprN_binary_inv)

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 7.1 Per-Op Zero-Copy `Bytes::Stream` Intrinsic Soundness -/

/-- Certified soundness of zero-copy `blake3.hash` on `Bytes::Stream`:
`IxVMIO::address_to_stream(Blake3::digest_bytes(Blake3::hash(bs)))` extends the heap
monotonically and produces the exact 32-byte BLAKE3 digest as a `Bytes::Stream`
without redundant `UInt8::from_field` lookups or `ByteList` copying. -/
theorem evalExpr_blake3_hash_stream_sound {world : World F}
    (hb3 : Blake3Contracts world) (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {bsVar : String}
    {bytes : List UInt8} {vBs r : SourceValue F} {h h' : Heap F}
    (hFind : locals.find? (·.1 == bsVar) = some (bsVar, vBs))
    (hStream : ByteStreamRel h bytes vBs)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::address_to_stream"
        [callE "Blake3::digest_bytes" [callE "Blake3::hash" [vE bsVar]]])) h r h') :
    Heap.Extends h h' ∧
    ByteStreamRel h' (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList r ∧
    (Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes) := by
  have hqA : qualifyName "IxVMIO::address_to_stream" = "IxVMIO::address_to_stream" := rfl
  have hqD : qualifyName "Blake3::digest_bytes" = "Blake3::digest_bytes" := rfl
  have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
    hqA, hqD, hqH] at ev
  obtain ⟨vDig, h2, evDig, hcalA⟩ := evalExpr_call1_inv ev
  obtain ⟨vCv, h1, evHash, hcalD⟩ := evalExpr_call1_inv evDig
  obtain ⟨vArg, h0, evVar, hcalH⟩ := evalExpr_call1_inv evHash
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv evVar
  rw [hFind] at hl; injection hl with hp; injection hp with _ hEq; subst hEq
  obtain ⟨ext1, rfl⟩ := hb3.hash hStream hcalH
  obtain ⟨rfl, rfl⟩ := hb3.digest_bytes hcalD
  have hlen32 : (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList.length = 32 :=
    Vector.length_toList
  obtain ⟨ext2, hOut⟩ := WitnessIO.ixvmIo_address_to_stream_sound hix hlen32 hcalA
  exact ⟨ext1.trans ext2, hOut, fun hnat => (hb3.hash_digest hStream hnat hcalH).2.2⟩

private theorem evalExpr_assertWordsEq8_inv {world : World F}
    {digVar : String} {words : List F} {body : Expr} :
    ∀ (ws : List Expr) (idx : Nat) (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F)
      (_ : locals.find? (·.1 == digVar) = some (digVar, .tuple (words.map .field))),
      EvalExpr world [] locals (qualifyExprF F (assertWordsEq8 digVar ws idx body)) h r h' →
      ∃ hMid, Heap.Extends h hMid ∧
        (∀ j (hj : j < ws.length), ∃ hm1 hm2, ∃ (hlt : idx + j < words.length),
          EvalExpr world [] locals (qualifyExprF F (ws[j]'hj)) hm1
            (.field (words[idx + j]'hlt)) hm2) ∧
        EvalExpr world [] locals (qualifyExprF F body) hMid r h'
  | [], _, _, h, _, _, _, ev =>
    ⟨h, Heap.Extends.refl _, fun _ hj => absurd hj (Nat.not_lt_zero _), ev⟩
  | w :: ws, idx, locals, h, h', r, hDig, ev => by
    simp only [assertWordsEq8, Lower.seqE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, vE] at ev
    obtain ⟨_, h1, evAE, evRest⟩ := evalExpr_let_wildcard_inv ev
    obtain ⟨vL, vR, h0, evIdx, evW, hEqLR, _⟩ := evalExpr_assertEq_inv evAE
    subst hEqLR
    obtain ⟨vDig, evDigV, hproj⟩ := evalExpr_index_inv evIdx
    obtain ⟨hlD, hEqH0⟩ := evalExpr_var_inv evDigV
    rw [hEqH0] at evW
    rw [hDig] at hlD; injection hlD with hp; injection hp with _ hEqD; subst hEqD
    have hidxLt : idx < words.length := by
      simp only [projectValue, pure, Except.pure] at hproj
      cases hget : (words.map (Value.field : F → SourceValue F))[idx]? with
      | none => rw [hget] at hproj; cases hproj
      | some _ =>
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        simpa using hlt
    have hmapLt : idx < (words.map (Value.field : F → SourceValue F)).length := by simpa using hidxLt
    simp only [projectValue, List.getElem?_eq_getElem hmapLt, List.getElem_map,
      pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    have ext01 : Heap.Extends h h1 := by
      obtain ⟨dW, evWN⟩ := Backward.EvalExprN.ofEvalExpr evW
      exact evWN.heap_extends
    obtain ⟨hMid, ext1m, hWords, evBody⟩ :=
      evalExpr_assertWordsEq8_inv ws (idx + 1) locals h1 h' r hDig evRest
    refine ⟨hMid, ext01.trans ext1m, ?_, evBody⟩
    intro j hj
    cases j with
    | zero => exact ⟨h, h1, by omega, by simpa [qualifyExprF] using evW⟩
    | succ j' =>
      obtain ⟨hm1, hm2, hlt, hev⟩ := hWords j' (by simpa using hj)
      have hidxEq : idx + (j' + 1) = idx + 1 + j' := by omega
      exact ⟨hm1, hm2, by omega, by simpa [hidxEq] using hev⟩

/-- Certified soundness of zero-copy authenticated witness streaming (`ixvm.io.read_auth_claim` /
`ixvm.io.read_auth_channel` returning `Bytes::Stream` directly with zero `bytestream_to_D5` copy):
any accepted derivation extends the heap monotonically, yields a finite valid `List UInt8`
represented directly by `r` (`ByteStreamRel h' bs r`), and verifies every expected digest word
against `Blake3::pack_digest(Blake3::hash(bs))`. -/
theorem evalExpr_authStream_zeroCopy_sound {world : World F}
    (hb3 : Blake3Contracts world)
    {locals : Environment F Nat}
    {streamExpr : Expr} {expectedWords : List Expr}
    {h h' : Heap F} {r : SourceValue F}
    (hRaw : ∀ vS h1,
      EvalExpr world [] locals (qualifyExprF F streamExpr) h vS h1 →
      Heap.Extends h h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs vS)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (authStreamExpr streamExpr expectedWords (vE "_auth_s"))) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8,
      ByteStreamRel h' bs r ∧
      isValidByteList (bs.map UInt8.toNat) ∧
      let digWords := (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList
      ∀ j (hj : j < expectedWords.length), ∃ hm1 hm2, ∃ (hlt : j < digWords.length),
        EvalExpr world []
          (("_auth_dig", .tuple (digWords.map .field)) :: ("_auth_s", r) :: locals)
          (qualifyExprF F (expectedWords[j]'hj)) hm1 (.field (digWords[j]'hlt)) hm2 := by
  have hqP : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := rfl
  have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
  simp only [authStreamExpr, letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqP, hqH] at ev
  obtain ⟨vS, h1, evStream, evLetDig⟩ := evalExpr_let_bind_inv ev
  obtain ⟨ext01, bs, hStream1⟩ := hRaw vS h1 evStream
  obtain ⟨vDig, h2, evPack, evAsserts⟩ := evalExpr_let_bind_inv evLetDig
  obtain ⟨vCv, h1b, evHash, hcalP⟩ := evalExpr_call1_inv evPack
  obtain ⟨vArg, h1a, evSV, hcalH⟩ := evalExpr_call1_inv evHash
  obtain ⟨hlS, h1aEq⟩ := evalExpr_var_inv evSV; simp at hlS; subst hlS
  rw [h1aEq] at hcalH
  obtain ⟨ext12, rfl⟩ := hb3.hash hStream1 hcalH
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest hcalP
  have hDigFind : (("_auth_dig",
      .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field)) ::
      ("_auth_s", vS) :: locals).find? (·.1 == "_auth_dig") =
    some ("_auth_dig",
      .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field)) := by
    simp
  obtain ⟨hMid, ext2m, hWords, evRet⟩ :=
    evalExpr_assertWordsEq8_inv expectedWords 0 _ h2 h' r hDigFind evAsserts
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRet
  obtain ⟨hlRet, hMidEq⟩ := evalExpr_var_inv evRet
  simp at hlRet; subst hlRet
  rw [← hMidEq] at ext2m
  have extTot : Heap.Extends h1 h' := ext12.trans ext2m
  refine ⟨ext01.trans extTot, bs, hStream1.mono extTot, isValidByteList_ofUInt8List bs, ?_⟩
  dsimp only
  intro j hj
  obtain ⟨hm1, hm2, hlt, hev⟩ := hWords j hj
  exact ⟨hm1, hm2, by simpa using hlt, by simpa using hev⟩

/-- Certified soundness of zero-copy `ixvm.io.read_channel` with `Bytes::Stream` key and output:
`IxVMIO::read_info(chE, IxVMIO::stream_to_addr32(key))` checks exact 32-byte key length and
returns a finite valid `Bytes::Stream`. -/
theorem evalExpr_ixvm_read_channel_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {chE : Expr} {keyVar : String}
    {keyBs : List UInt8} {vKey r : SourceValue F} {h h' : Heap F}
    (hFind : locals.find? (·.1 == keyVar) = some (keyVar, vKey))
    (hKeyStream : ByteStreamRel h keyBs vKey)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_info"
        [chE, callE "IxVMIO::stream_to_addr32" [vE keyVar]])) h r h') :
    Heap.Extends h h' ∧ keyBs.length = 32 ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hqI : qualifyName "IxVMIO::read_info" = "IxVMIO::read_info" := rfl
  have hqA : qualifyName "IxVMIO::stream_to_addr32" = "IxVMIO::stream_to_addr32" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqI, hqA] at ev
  obtain ⟨vCh, vAddr, h1, h2, evCh, evAddr, hcalI⟩ := evalExpr_call2_inv ev
  have ext01 : Heap.Extends h h1 := by
    obtain ⟨dC, evCN⟩ := Backward.EvalExprN.ofEvalExpr evCh
    exact evCN.heap_extends
  obtain ⟨vK, h1b, evKV, hcalA⟩ := evalExpr_call1_inv evAddr
  obtain ⟨hlK, rfl⟩ := evalExpr_var_inv evKV
  rw [hFind] at hlK; injection hlK with hp; injection hp with _ hEqK; subst hEqK
  obtain ⟨rfl, hlen32, _⟩ := WitnessIO.ixvmIo_stream_to_addr32_sound hix (hKeyStream.mono ext01) hcalA
  obtain ⟨ext12, bs, hStream, hValid⟩ := ixvmIo_read_info_sound hix hcalI
  exact ⟨ext01.trans ext12, hlen32, bs, hStream, hValid⟩

/-- Certified soundness of zero-copy `ixvm.io.read_tag` with `Bytes::Stream` key:
`IxVMIO::read_tag(chE, IxVMIO::stream_to_addr32(key))` checks exact 32-byte key length and
returns a `< 2^56` field tag. -/
theorem evalExpr_ixvm_read_tag_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {chE : Expr} {keyVar : String}
    {keyBs : List UInt8} {vKey r : SourceValue F} {h h' : Heap F}
    (hFind : locals.find? (·.1 == keyVar) = some (keyVar, vKey))
    (hKeyStream : ByteStreamRel h keyBs vKey)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_tag"
        [chE, callE "IxVMIO::stream_to_addr32" [vE keyVar]])) h r h') :
    Heap.Extends h h' ∧ keyBs.length = 32 ∧ ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F) := by
  have hqT : qualifyName "IxVMIO::read_tag" = "IxVMIO::read_tag" := rfl
  have hqA : qualifyName "IxVMIO::stream_to_addr32" = "IxVMIO::stream_to_addr32" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqT, hqA] at ev
  obtain ⟨vCh, vAddr, h1, h2, evCh, evAddr, hcalT⟩ := evalExpr_call2_inv ev
  have ext01 : Heap.Extends h h1 := by
    obtain ⟨dC, evCN⟩ := Backward.EvalExprN.ofEvalExpr evCh
    exact evCN.heap_extends
  obtain ⟨vK, h1b, evKV, hcalA⟩ := evalExpr_call1_inv evAddr
  obtain ⟨hlK, rfl⟩ := evalExpr_var_inv evKV
  rw [hFind] at hlK; injection hlK with hp; injection hp with _ hEqK; subst hEqK
  obtain ⟨rfl, hlen32, _⟩ := WitnessIO.ixvmIo_stream_to_addr32_sound hix (hKeyStream.mono ext01) hcalA
  obtain ⟨rfl, n, hlt, hr⟩ := ixvmIo_read_tag_sound hix hcalT
  exact ⟨ext01, hlen32, n, hlt, hr⟩


/-! ### 7.3 Whole-Program Backward Simulation for `rewriteByteListProgram` -/

omit [DecidableEq F] in
private theorem constantSafeForByteList_streamValRel {d : WitnessIO.DataByteListDesc}
    {hOpt hOrig : Heap F} :
    ∀ {c : Constant F}, ConstantSafeForByteList d c →
      StreamValRel d hOpt hOrig (c.toValue : SourceValue F) (c.toValue : SourceValue F)
  | .field x, _ => by
    simp only [Constant.toValue, Value.mapAddress]
    exact .field x
  | .tuple xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    have hgo : ∀ {ys : List (Constant F)},
        (∀ y ∈ ys, ConstantSafeForByteList d y) →
        (∀ y ∈ ys, ConstantSafeForByteList d y →
          StreamValRel d hOpt hOrig (y.toValue : SourceValue F) (y.toValue : SourceValue F)) →
        List.Forall₂ (StreamValRel d hOpt hOrig)
          (ys.map (Constant.toValue : Constant F → SourceValue F))
          (ys.map (Constant.toValue : Constant F → SourceValue F)) := by
      intro ys
      induction ys with
      | nil => intro _ _; exact .nil
      | cons y ys ih =>
        intro hy hstep
        exact .cons (hstep y List.mem_cons_self (hy y List.mem_cons_self))
          (ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz => hstep z (List.mem_cons_of_mem _ hz)))
    have hres := hgo hc (fun y _ hcy => constantSafeForByteList_streamValRel hcy)
    simp only [Constant.toValue, Value.mapAddress]
    exact .tuple hres
  | .construct nm ctor xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    rcases hc with ⟨hne1, hne2, hxs⟩
    have hgo : ∀ {ys : List (Constant F)},
        (∀ y ∈ ys, ConstantSafeForByteList d y) →
        (∀ y ∈ ys, ConstantSafeForByteList d y →
          StreamValRel d hOpt hOrig (y.toValue : SourceValue F) (y.toValue : SourceValue F)) →
        List.Forall₂ (StreamValRel d hOpt hOrig)
          (ys.map (Constant.toValue : Constant F → SourceValue F))
          (ys.map (Constant.toValue : Constant F → SourceValue F)) := by
      intro ys
      induction ys with
      | nil => intro _ _; exact .nil
      | cons y ys ih =>
        intro hy hstep
        exact .cons (hstep y List.mem_cons_self (hy y List.mem_cons_self))
          (ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz => hstep z (List.mem_cons_of_mem _ hz)))
    have hres := hgo hxs (fun y _ hcy => constantSafeForByteList_streamValRel hcy)
    simp only [Constant.toValue, Value.mapAddress]
    exact .construct hne1 hne2 hres
  | .ptr _ a, _ => Empty.elim a
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

private theorem ty_subst_nil (t : Lower.Ty) : t.subst [] = t :=
  Aiur.Generic.Ty.subst_nil t

mutual

private theorem exprSafeForByteListElim_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {e : Expr}, exprSafeForByteListElim d e = true → isPlainExpr e = true
  | .literal _, _ => by simp [isPlainExpr]
  | .var _, _ => by simp [isPlainExpr]
  | .tuple xs, h | .array xs, h | .builtin _ xs, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    exact exprListSafeForByteListElim_plain h
  | .construct nm targs ctor xs, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    split at h
    · simp only [Bool.and_eq_true] at h
      exact exprListSafeForByteListElim_plain h.2
    · simp only [Bool.and_eq_true] at h
      exact exprListSafeForByteListElim_plain h.2
  | .call _ _ xs, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp only [isPlainExpr]
    exact exprListSafeForByteListElim_plain h.2
  | .index x _, h | .project x _, h | .store x, h | .load x, h | .neg x, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    exact exprSafeForByteListElim_plain h
  | .hint _ k _, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp only [isPlainExpr]
    exact exprSafeForByteListElim_plain h.2
  | .binary _ l r, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain h.1, exprSafeForByteListElim_plain h.2]
  | .letValue _ val body, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain h.1.2, exprSafeForByteListElim_plain h.2]
  | .matchValue scrut arms, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain h.1.1, armsSafeForByteListElim_plain h.2]
  | .global _ _, h | .control _ _, h | .constructAs _ _ _ _, h | .record _ _, h
  | .member _ _, h | .update _ _, h | .repeat _ _, h | .slice _ _ _, h => by
    simp [exprSafeForByteListElim] at h
termination_by e _ => sizeOf e

private theorem exprListSafeForByteListElim_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {xs : List Expr}, exprListSafeForByteListElim d xs = true → isPlainList xs = true
  | [], _ => by simp [isPlainList]
  | x :: xs, h => by
    simp only [exprListSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainList, exprSafeForByteListElim_plain h.1, exprListSafeForByteListElim_plain h.2]
termination_by xs _ => sizeOf xs

private theorem armsSafeForByteListElim_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)}, armsSafeForByteListElim d arms = true → isPlainArms arms = true
  | [], _ => by simp [isPlainArms]
  | (_, b) :: rest, h => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainArms, exprSafeForByteListElim_plain h.1, armsSafeForByteListElim_plain h.2]
termination_by arms _ => sizeOf arms

end

private theorem lookup_mem {α : Type} {xs : List (String × α)} {k : String} {v : α}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.lookup] at h
    cases hk : (k == k0) with
    | true =>
      rw [hk] at h; injection h with hv; subst hv
      have hkEq : k = k0 := beq_iff_eq.mp hk
      subst hkEq; exact List.mem_cons_self
    | false =>
      rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_filter_fst {α : Type} (p : String → Bool)
    (xs : List (String × α)) (k : String) :
    (xs.filter fun a => p a.1).lookup k = if p k then xs.lookup k else none := by
  induction xs with
  | nil => simp [List.lookup]
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.filter_cons]
    cases hp : p k0 with
    | true =>
      simp only [↓reduceIte, List.lookup]
      cases hk : (k == k0) with
      | true =>
        have hkEq : k = k0 := beq_iff_eq.mp hk
        subst hkEq; simp [hp]
      | false =>
        exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.lookup]
      cases hk : (k == k0) with
      | true =>
        have hkEq : k = k0 := beq_iff_eq.mp hk
        subst hkEq; rw [ih]; simp [hp]
      | false =>
        exact ih

private theorem lookup_dropBoundStepped (bound : List String)
    (stepped : List (String × String × String)) (k : String) :
    (dropBoundStepped bound stepped).lookup k = if !bound.contains k then stepped.lookup k else none :=
  lookup_filter_fst (fun s => !bound.contains s) stepped k

private theorem lookup_dropBoundLoadMap (bound : List String)
    (loadMap : List (String × String)) (k : String) :
    (dropBoundLoadMap bound loadMap).lookup k = if !bound.contains k then loadMap.lookup k else none :=
  lookup_filter_fst (fun s => !bound.contains s) loadMap k

private theorem find?_append_left_of_not_mem {α : Type}
    {xs ys : List (String × α)} {k : String}
    (hnot : ∀ a ∈ xs, a.1 ≠ k) :
    (xs ++ ys).find? (·.1 == k) = ys.find? (·.1 == k) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.find?]
    have hne : a.1 ≠ k := hnot a List.mem_cons_self
    simp [beq_eq_false_iff_ne.mpr hne, ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))]

private theorem lookup_append_left_of_not_mem {α : Type}
    {xs ys : List (String × α)} {k : String}
    (hnot : ∀ a ∈ xs, a.1 ≠ k) :
    (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.cons_append, List.lookup]
    have hne : k ≠ k0 := Ne.symm (hnot (k0, v0) List.mem_cons_self)
    simp [beq_eq_false_iff_ne.mpr hne, ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))]

/-- Environment simulation invariant tying together `rewriteByteListExpr`'s fresh counter `c`,
`stepped` cache, `loadMap` tail-unboxing map, `ByteListAbsTy` environment `env`, and the
`worldOpt`/`worldOrig` local environments and heaps. -/
structure StreamEnvRel (d : WitnessIO.DataByteListDesc) (enums : List Aiur.Generic.EnumDecl)
    (c : Nat) (stepped : List (String × String × String))
    (loadMap : List (String × String)) (env : List (String × ByteListAbsTy))
    (hOpt hOrig : Heap F) (localsOpt localsOrig : Environment F Nat) : Prop where
  stepped_fresh : ∀ sVar bNm rNm, (sVar, bNm, rNm) ∈ stepped →
    !isZbsName sVar = true ∧ ∃ k < c, bNm = zbsByteVar k ∧ rNm = zbsRestVar k
  loadMap_fresh : ∀ q rNm, (q, rNm) ∈ loadMap →
    !isZbsName q = true ∧ ∃ k < c, rNm = zbsRestVar k
  regular : ∀ x t vOpt,
    !isZbsName x = true →
    loadMap.lookup x = none →
    env.lookup x = some t →
    localsOpt.find? (·.1 == x) = some (x, vOpt) →
    ∃ vOrig,
      localsOrig.find? (·.1 == x) = some (x, vOrig) ∧
      StreamValRel d hOpt hOrig vOpt vOrig ∧
      ValHasAbsTy d enums hOpt t vOpt
  stepped_ok : ∀ sVar bNm rNm,
    stepped.lookup sVar = some (bNm, rNm) →
    ∃ (b : UInt8) (rest : List UInt8) (rVal : SourceValue F)
      (tailAddr : Nat) (vTailOrig : SourceValue F),
      localsOpt.find? (·.1 == bNm) = some (bNm, .field (b.toNat : F)) ∧
      localsOpt.find? (·.1 == rNm) = some (rNm, rVal) ∧
      ByteStreamRel hOpt rest rVal ∧
      localsOrig.find? (·.1 == sVar) = some (sVar,
        .construct (qualified d.enumName) d.consCtor
          [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr]) ∧
      hOrig[tailAddr]? = some vTailOrig ∧
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig
  loadMap_ok : ∀ q rNm,
    loadMap.lookup q = some rNm →
    env.lookup q = some (.ptr (.enum d.enumName)) ∧
    ∃ (rest : List UInt8) (rVal : SourceValue F)
      (tailAddr : Nat) (vTailOrig : SourceValue F),
      localsOpt.find? (·.1 == rNm) = some (rNm, rVal) ∧
      ByteStreamRel hOpt rest rVal ∧
      localsOrig.find? (·.1 == q) = some (q, .ptr (.enum (qualified d.enumName)) tailAddr) ∧
      hOrig[tailAddr]? = some vTailOrig ∧
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig

omit [DecidableEq F] in
private theorem StreamEnvRel.mono {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOpt' hOrig hOrig' : Heap F} {localsOpt localsOrig : Environment F Nat}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums c stepped loadMap env hOpt' hOrig' localsOpt localsOrig where
  stepped_fresh := h.stepped_fresh
  loadMap_fresh := h.loadMap_fresh
  regular x t vOpt hz hlm henv hopt := by
    obtain ⟨vOrig, horig, hr, ht⟩ := h.regular x t vOpt hz hlm henv hopt
    exact ⟨vOrig, horig, hr.mono extOpt extOrig, ht.mono extOpt⟩
  stepped_ok sVar bNm rNm hst := by
    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
      h.stepped_ok sVar bNm rNm hst
    exact ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs.mono extOpt, hs, Blake3Spec.cell_extend extOrig hget, hdl.mono extOrig⟩
  loadMap_ok q rNm hlm := by
    obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
      h.loadMap_ok q rNm hlm
    exact ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs.mono extOpt, hq, Blake3Spec.cell_extend extOrig hget, hdl.mono extOrig⟩

omit [DecidableEq F] in
private theorem StreamEnvRel.weaken_c {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c c' : Nat} (hle : c ≤ c')
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums c' stepped loadMap env hOpt hOrig localsOpt localsOrig where
  stepped_fresh sVar bNm rNm hmem := by
    obtain ⟨hz, k, hk, hb, hr⟩ := h.stepped_fresh sVar bNm rNm hmem
    exact ⟨hz, k, Nat.lt_of_lt_of_le hk hle, hb, hr⟩
  loadMap_fresh q rNm hmem := by
    obtain ⟨hz, k, hk, hr⟩ := h.loadMap_fresh q rNm hmem
    exact ⟨hz, k, Nat.lt_of_lt_of_le hk hle, hr⟩
  regular := h.regular
  stepped_ok := h.stepped_ok
  loadMap_ok := h.loadMap_ok

omit [DecidableEq F] in
private theorem StreamEnvRel.bind_zbs3 {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {vH vB vR : SourceValue F}
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums (c + 1) stepped loadMap env hOpt hOrig
      ((zbsHasVar c, vH) :: (zbsByteVar c, vB) :: (zbsRestVar c, vR) :: localsOpt) localsOrig where
  stepped_fresh sVar bNm rNm hmem := by
    obtain ⟨hz, k, hk, hb, hr⟩ := h.stepped_fresh sVar bNm rNm hmem
    exact ⟨hz, k, by omega, hb, hr⟩
  loadMap_fresh q rNm hmem := by
    obtain ⟨hz, k, hk, hr⟩ := h.loadMap_fresh q rNm hmem
    exact ⟨hz, k, by omega, hr⟩
  regular x t vOpt hz hlm henv hopt := by
    have h1 : zbsHasVar c ≠ x := (ne_zbsHasVar_of_not_zbs hz c).symm
    have h2 : zbsByteVar c ≠ x := (ne_zbsByteVar_of_not_zbs hz c).symm
    have h3 : zbsRestVar c ≠ x := (ne_zbsRestVar_of_not_zbs hz c).symm
    simp only [List.find?, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
      beq_eq_false_iff_ne.mpr h3] at hopt
    exact h.regular x t vOpt hz hlm henv hopt
  stepped_ok sVar bNm rNm hst := by
    obtain ⟨_, k, hk, rfl, rfl⟩ := h.stepped_fresh sVar bNm rNm (lookup_mem hst)
    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
      h.stepped_ok sVar (zbsByteVar k) (zbsRestVar k) hst
    have hB1 : zbsHasVar c ≠ zbsByteVar k := zbsHasVar_ne_zbsByteVar c k
    have hB2 : zbsByteVar c ≠ zbsByteVar k := fun he => absurd (zbsByteVar_inj he) (by omega)
    have hB3 : zbsRestVar c ≠ zbsByteVar k := (zbsByteVar_ne_zbsRestVar k c).symm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj he) (by omega)
    refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, hs, hget, hdl⟩
    · simp [List.find?, beq_eq_false_iff_ne.mpr hB1, beq_eq_false_iff_ne.mpr hB2,
        beq_eq_false_iff_ne.mpr hB3, hb]
    · simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
        beq_eq_false_iff_ne.mpr hR3, hr]
  loadMap_ok q rNm hlm := by
    obtain ⟨_, k, hk, rfl⟩ := h.loadMap_fresh q rNm (lookup_mem hlm)
    obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
      h.loadMap_ok q (zbsRestVar k) hlm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj he) (by omega)
    refine ⟨henv, rest, rVal, tailAddr, vTailOrig, ?_, hbs, hq, hget, hdl⟩
    simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
      beq_eq_false_iff_ne.mpr hR3, hr]

omit [DecidableEq F] in
private theorem StreamEnvRel.add_stepped {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {sVar : String} {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (hsZbs : !isZbsName sVar = true)
    (hb : localsOpt.find? (·.1 == zbsByteVar k) = some (zbsByteVar k, .field (b.toNat : F)))
    (hr : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hs : localsOrig.find? (·.1 == sVar) = some (sVar,
      .construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr]))
    (hget : hOrig[tailAddr]? = some vTailOrig)
    (hdl : WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums c ((sVar, zbsByteVar k, zbsRestVar k) :: stepped) loadMap env
      hOpt hOrig localsOpt localsOrig where
  stepped_fresh sv bn rn hmem := by
    rcases List.mem_cons.mp hmem with heq | hrest
    · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
      exact ⟨hsZbs, k, hk, rfl, rfl⟩
    · exact h.stepped_fresh sv bn rn hrest
  loadMap_fresh := h.loadMap_fresh
  regular := h.regular
  stepped_ok sv bn rn hst := by
    simp only [List.lookup] at hst
    cases hEq : (sv == sVar) with
    | true =>
      rw [hEq] at hst; injection hst with hp; injection hp with hbn hrn; subst hbn hrn
      have hsv : sv = sVar := beq_iff_eq.mp hEq
      subst hsv
      exact ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩
    | false =>
      rw [hEq] at hst
      exact h.stepped_ok sv bn rn hst
  loadMap_ok := h.loadMap_ok

omit [DecidableEq F] in
private theorem StreamEnvRel.extend_pat {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {bindsOpt bindsOrig : Environment F Nat} {bindsAbs : List (String × ByteListAbsTy)}
    {bound : List String}
    (hRelO : List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bindsOpt bindsOrig)
    (hRelA : List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bindsOpt bindsAbs)
    (hZbs : ∀ b ∈ bindsOpt, !isZbsName b.1 = true)
    (hNames : bindsOpt.map Prod.fst = bound)
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums c (dropBoundStepped bound stepped) (dropBoundLoadMap bound loadMap)
      (bindsAbs ++ env) hOpt hOrig (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig) := by
  have hOrigNames : bindsOrig.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelA hZbs hNames h
    induction hRelO with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hAbsNames : bindsAbs.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelO hZbs hNames h
    induction hRelA with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hNotZbsOpt : ∀ z, isZbsName z = true → ∀ b ∈ bindsOpt, b.1 ≠ z := by
    intro z hz b hb heq
    have hnb := hZbs b hb
    rw [heq, hz] at hnb; cases hnb
  have hSkipOrig : ∀ x, bound.contains x = false → ∀ b ∈ bindsOrig, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hOrigNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  have hSkipAbs : ∀ x, bound.contains x = false → ∀ b ∈ bindsAbs, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hAbsNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => by
        exact h.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := fun q rn hm => by
        exact h.loadMap_fresh q rn (List.mem_of_mem_filter hm)
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro x t vOpt hxZbs hlm henv hopt
    have hgo : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = false →
        (bo ++ localsOpt).find? (·.1 == x) = localsOpt.find? (·.1 == x) ∧
        (bi ++ localsOrig).find? (·.1 == x) = localsOrig.find? (·.1 == x) ∧
        (ba ++ env).lookup x = env.lookup x := by
      intro bo bi ba h1 h2 hnc
      induction h1 generalizing ba with
      | nil => cases h2; exact ⟨rfl, rfl, rfl⟩
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
        have hne1 : a1.1 ≠ x := Ne.symm hnc.1
        have hne2 : a2.1 ≠ x := by rw [← hd.1]; exact hne1
        have hne3 : x ≠ a3.1 := by rw [← hd2.1]; exact hnc.1
        obtain ⟨r1, r2, r3⟩ := ih tl2 hnc.2
        refine ⟨by simp [beq_eq_false_iff_ne.mpr hne1, r1],
                by simp [beq_eq_false_iff_ne.mpr hne2, r2],
                by simp [List.lookup, beq_eq_false_iff_ne.mpr hne3, r3]⟩
    have hhit : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = true →
        (ba ++ env).lookup x = some t →
        (bo ++ localsOpt).find? (·.1 == x) = some (x, vOpt) →
        ∃ vOrig, (bi ++ localsOrig).find? (·.1 == x) = some (x, vOrig) ∧
          StreamValRel d hOpt hOrig vOpt vOrig ∧ ValHasAbsTy d enums hOpt t vOpt := by
      intro bo bi ba h1 h2 hc ha ho
      induction h1 generalizing ba with
      | nil => simp at hc
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        rcases a1 with ⟨k1, v1⟩; rcases a2 with ⟨k2, v2⟩; rcases a3 with ⟨k3, t3⟩
        dsimp only at hd hd2
        rcases hd with ⟨rfl, hrv⟩; rcases hd2 with ⟨rfl, htv⟩
        by_cases hkx : k1 = x
        · subst hkx
          simp only [List.cons_append, List.find?, beq_self_eq_true, Option.some.injEq,
            Prod.mk.injEq, true_and] at ho
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at ha
          subst ho ha
          exact ⟨v2, by simp, hrv, htv⟩
        · have hne' : x ≠ k1 := Ne.symm hkx
          simp only [List.map_cons, List.contains_cons, beq_eq_false_iff_ne.mpr hne',
            Bool.false_or] at hc
          simp only [List.cons_append, List.find?, beq_eq_false_iff_ne.mpr hkx] at ho ⊢
          simp only [List.cons_append, List.lookup, beq_eq_false_iff_ne.mpr hne'] at ha
          exact ih tl2 hc ha ho
    cases hbx : bound.contains x with
    | true =>
      rw [← hNames] at hbx
      exact hhit hRelO hRelA hbx henv hopt
    | false =>
      have hbx' : (bindsOpt.map Prod.fst).contains x = false := by rw [hNames]; exact hbx
      obtain ⟨r1, r2, r3⟩ := hgo hRelO hRelA hbx'
      rw [r1] at hopt; rw [r3] at henv; rw [r2]
      rw [lookup_dropBoundLoadMap] at hlm
      simp only [hbx, Bool.not_false, ↓reduceIte] at hlm
      exact h.regular x t vOpt hxZbs hlm henv hopt
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped] at hst
    cases hbc : bound.contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k, _, rfl, rfl⟩ := h.stepped_fresh sv bn rn (lookup_mem hst)
      obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
        h.stepped_ok sv (zbsByteVar k) (zbsRestVar k) hst
      refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, ?_, hget, hdl⟩
      · rw [find?_append_left_of_not_mem (hNotZbsOpt _ (isZbsName_zbsByteVar k))]; exact hb
      · rw [find?_append_left_of_not_mem (hNotZbsOpt _ (isZbsName_zbsRestVar k))]; exact hr
      · rw [find?_append_left_of_not_mem (hSkipOrig sv hbc)]; exact hs
  · intro q rn hlm
    rw [lookup_dropBoundLoadMap] at hlm
    cases hbc : bound.contains q with
    | true => rw [hbc] at hlm; simp at hlm
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hlm
      obtain ⟨_, k, _, rfl⟩ := h.loadMap_fresh q rn (lookup_mem hlm)
      obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
        h.loadMap_ok q (zbsRestVar k) hlm
      refine ⟨?_, rest, rVal, tailAddr, vTailOrig, ?_, hbs, ?_, hget, hdl⟩
      · rw [lookup_append_left_of_not_mem (hSkipAbs q hbc)]; exact henv
      · rw [find?_append_left_of_not_mem (hNotZbsOpt _ (isZbsName_zbsRestVar k))]; exact hr
      · rw [find?_append_left_of_not_mem (hSkipOrig q hbc)]; exact hq

omit [Field F] [DecidableEq F] in
private theorem consArmBinds_names (p0 p1 : Pat) (v0 v1 : SourceValue F)
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true) :
    (consArmBinds p0 p1 v0 v1).map Prod.fst = p0.bindingNames ++ p1.bindingNames := by
  cases p0 <;> simp [isSimpleByteListPat] at h0 <;>
    (cases p1 <;> simp [isSimpleByteListPat] at h1 <;>
      simp [consArmBinds, Aiur.Generic.Pattern.bindingNames])

private theorem firstNilArm_selectArm {d : WitnessIO.DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstNilArm d arms = some eNil →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.nilCtor [])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some ([], qualifyExprF F eNil))
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hAll, hNil => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstNilArm at hNil
    cases p with
    | wildcard =>
      simp only [isNilArmPat, ↓reduceIte, Option.some.injEq] at hNil
      subst hNil
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [isNilArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hNil
            subst hNil
            rw [qualifyPatF_construct_named]
            simp only [qualifyName_eq_qualified_of_noColon hNoCol, World.matchPattern,
              matchPatternWith, constructorName_named_nil, List.length_map, List.length_nil,
              bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false,
              matchListWith_attach, matchListWith_map, matchListWith,
              bind, Except.bind, pure, Except.pure]
          | cons p0 ps1 =>
            cases ps1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons p1 ps2 =>
              cases ps2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, _⟩
                simp only [isNilArmPat, Bool.false_eq_true, ↓reduceIte] at hNil
                rw [qualifyPatF_construct_named]
                simp [qualifyName_eq_qualified_of_noColon hNoCol, World.matchPattern, matchPatternWith,
                  constructorName_named_nil, pure, Except.pure]
                exact firstNilArm_selectArm hNoCol hNeCtor hAllRest hNil
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstConsArm_selectArm {d : WitnessIO.DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    {v0 v1 : SourceValue F} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.consCtor [v0, v1])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (consArmBinds p0 p1 v0 v1, qualifyExprF F eCons))
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hAll, hCons => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstConsArm at hCons
    cases p with
    | wildcard =>
      simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [matchConsArmPat] at hCons
            rw [qualifyPatF_construct_named]
            simp [qualifyName_eq_qualified_of_noColon hNoCol, World.matchPattern, matchPatternWith,
              constructorName_named_nil, pure, Except.pure]
            exact firstConsArm_selectArm hNoCol hNeCtor hAllRest hCons
          | cons q0 qs1 =>
            cases qs1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons q1 qs2 =>
              cases qs2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, hq0⟩, hq1⟩, _⟩
                simp only [matchConsArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at hCons
                rcases hCons with ⟨rfl, rfl, rfl⟩
                rw [qualifyPatF_construct_named]
                simp only [qualifyName_eq_qualified_of_noColon hNoCol, World.matchPattern,
                  matchPatternWith, constructorName_named_nil, List.length_map, List.length_cons,
                  List.length_nil, bne_self_eq_false, Bool.or_self,
                  matchListWith_attach, matchListWith_map]
                cases q0 <;> simp [isSimpleByteListPat] at hq0 <;>
                  (cases q1 <;> simp [isSimpleByteListPat] at hq1 <;>
                    simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
                      matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure])
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstNilArm_safe_ty {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hNilF : findEnumCtorFields prog.enums d.enumName d.nilCtor = some []) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstNilArm d arms = some eNil →
      exprSafeForByteListElim d eNil = true ∧ inferAbsTy? prog d env eNil = some tOut
  | [], _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, eNil, hSafe, hVal, hTy, hNil => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstNilArm at hNil
        split at hNil
        · next hIsNil =>
          injection hNil with heq; subst heq
          have hEnvEq : env' = env := by
            cases p with
            | wildcard => simp [bindPatAbsTy?] at hb; exact hb.symm
            | construct t ctor ps =>
              cases t with
              | named nm args =>
                cases args with
                | nil =>
                  cases ps with
                  | nil =>
                    simp only [isNilArmPat, Bool.and_eq_true, beq_iff_eq] at hIsNil
                    rcases hIsNil with ⟨rfl, rfl⟩
                    simp [bindPatAbsTy?, hNilF, absTyOfLowerList, bindPatListAbsTy?] at hb
                    exact hb.symm
                  | cons _ _ => simp [isNilArmPat] at hIsNil
                | cons _ _ => simp [isNilArmPat] at hIsNil
              | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIsNil
            | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
            | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIsNil
          subst hEnvEq
          exact ⟨hSafe.1, by rw [ht1, ht1Eq.1]⟩
        · cases rest with
          | nil => simp [firstNilArm] at hNil
          | cons a as =>
            exact firstNilArm_safe_ty hNilF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hNil

private def simpleByteListPatsNe : Pat → Pat → Prop
  | .bind x, .bind y => x ≠ y
  | _, _ => True

private def consAbsEnvPrefix (d : WitnessIO.DataByteListDesc) (p0 p1 : Pat) :
    List (String × ByteListAbsTy) :=
  (match p0 with | .bind q0 => [(q0, ByteListAbsTy.pf)] | _ => []) ++
  (match p1 with | .bind q1 => [(q1, ByteListAbsTy.ptr (.enum d.enumName))] | _ => [])

private def consOptLocals (p0 p1 : Pat) (useLM : Bool)
    (vB vR : SourceValue F) (hOptLen : Nat) (localsOpt : Environment F Nat) : Environment F Nat :=
  let localsMid : Environment F Nat := match p0 with
    | .bind q0 => (q0, vB) :: localsOpt
    | _ => localsOpt
  match p1, useLM with
  | .bind q1, false => (q1, Value.ptr vR.type hOptLen) :: localsMid
  | _, _ => localsMid

private def consOptHeap (p1 : Pat) (useLM : Bool) (hOpt : Heap F) (vR : SourceValue F) : Heap F :=
  match p1, useLM with
  | .bind _, false => hOpt ++ [vR]
  | _, _ => hOpt

private theorem firstConsArm_safe_ty {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hEnAny : prog.enums.any (·.name == d.enumName) = true)
    (hConsF : findEnumCtorFields prog.enums d.enumName d.consCtor =
      some [.field, .ptr (.named d.enumName [])]) :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstConsArm d arms = some (p0, p1, eCons) →
      isSimpleByteListPat p0 = true ∧ isSimpleByteListPat p1 = true ∧
      simpleByteListPatsNe p0 p1 ∧
      exprSafeForByteListElim d eCons = true ∧
      inferAbsTy? prog d (consAbsEnvPrefix d p0 p1 ++ env) eCons = some tOut
  | [], _, _, _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, p0, p1, eCons, hSafe, hVal, hTy, hCons => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstConsArm at hCons
        cases hm : matchConsArmPat d p with
        | none =>
          rw [hm] at hCons
          cases rest with
          | nil => simp [firstConsArm] at hCons
          | cons a as =>
            exact firstConsArm_safe_ty hEnAny hConsF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hCons
        | some pp =>
          rw [hm] at hCons
          rcases pp with ⟨q0, q1⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCons
          rcases hCons with ⟨rfl, rfl, rfl⟩
          cases p with
          | wildcard =>
            simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp only [bindPatAbsTy?, Option.some.injEq] at hb; subst hb
            exact ⟨rfl, rfl, trivial, hSafe.1, by simpa [consAbsEnvPrefix, ht1Eq.1] using ht1⟩
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                cases ps with
                | nil => simp [matchConsArmPat] at hm
                | cons a0 as1 =>
                  cases as1 with
                  | nil => simp [matchConsArmPat] at hm
                  | cons a1 as2 =>
                    cases as2 with
                    | nil =>
                      simp only [matchConsArmPat] at hm
                      split at hm
                      · next hEq =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                        rcases hEq with ⟨rfl, rfl⟩
                        simp only [Option.some.injEq, Prod.mk.injEq] at hm
                        rcases hm with ⟨rfl, rfl⟩
                        have hValP := hVal.1
                        simp only [isValidByteListArmPat, beq_self_eq_true, Bool.and_self,
                          Bool.true_and, Bool.and_eq_true] at hValP
                        rcases hValP with ⟨⟨hs0, hs1⟩, hne01⟩
                        have hAbsF : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
                            [.pf, .ptr (.enum d.enumName)] := by
                          simp [absTyOfLowerList, absTyOfLower, hEnAny]
                        simp only [bindPatAbsTy?, beq_self_eq_true, ↓reduceIte, hConsF, hAbsF,
                          List.length_cons, List.length_nil, bindPatListAbsTy?] at hb
                        have hEnv' : env' = consAbsEnvPrefix d a0 a1 ++ env := by
                          unfold consAbsEnvPrefix
                          cases a0 <;> simp [isSimpleByteListPat] at hs0 <;>
                            (cases a1 <;> simp [isSimpleByteListPat] at hs1 <;>
                              simp [bindPatAbsTy?] at hb <;> exact hb.symm)
                        have hNeProp : simpleByteListPatsNe a0 a1 := by
                          cases a0 with
                          | bind x =>
                            cases a1 with
                            | bind y => simpa [simpleByteListPatsNe] using hne01
                            | _ => trivial
                          | _ => trivial
                        rw [hEnv'] at ht1
                        exact ⟨hs0, hs1, hNeProp, hSafe.1, by rw [ht1, ht1Eq.1]⟩
                      · cases hm
                    | cons _ _ => simp [matchConsArmPat] at hm
              | cons _ _ => simp [matchConsArmPat] at hm
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm

private theorem armsMatchByteList_scrutTy {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {scrutTy tOut : ByteListAbsTy}
    (hEnSome : (prog.enums.find? (·.name == d.enumName)).isSome = true) :
    ∀ {arms : List (Pat × Expr)},
      armsMatchByteList d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env scrutTy arms = some tOut →
      scrutTy = .enum d.enumName
  | [], hMatch, _, _ => by simp [armsMatchByteList] at hMatch
  | (p, b) :: rest, hMatch, hVal, hTy => by
    simp only [armsMatchByteList, List.any_cons, Bool.or_eq_true] at hMatch
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p scrutTy env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        rcases hMatch with hMent | hRest
        · cases p with
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                have hNmEq : nm = d.enumName := by
                  have hv := hVal.1
                  cases ps with
                  | nil =>
                    simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                    exact hv.1
                  | cons q0 qs1 =>
                    cases qs1 with
                    | nil => simp [isValidByteListArmPat] at hv
                    | cons q1 qs2 =>
                      cases qs2 with
                      | nil =>
                        simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                        exact hv.1.1.1.1
                      | cons _ _ => simp [isValidByteListArmPat] at hv
                subst hNmEq
                cases scrutTy with
                | «enum» en' =>
                  simp only [bindPatAbsTy?] at hb
                  split at hb
                  · next heq => exact congrArg ByteListAbsTy.enum (beq_iff_eq.mp heq).symm
                  · cases hb
                | pf =>
                  simp only [bindPatAbsTy?] at hb
                  cases hfd : prog.enums.find? (·.name == d.enumName) with
                  | none => rw [hfd] at hEnSome; simp at hEnSome
                  | some _ => rw [hfd] at hb; simp at hb
                | tuple _ | ptr _ => simp [bindPatAbsTy?] at hb
              | cons _ _ => simp [isValidByteListArmPat] at hVal
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hVal
          | wildcard => simp [patMentionsEnum] at hMent
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isValidByteListArmPat] at hVal
        · cases rest with
          | nil => simp at hRest
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env scrutTy (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              exact armsMatchByteList_scrutTy hEnSome hRest hVal.2 ht2

private theorem varOnlyLoadedIn_firstNilArm {d : WitnessIO.DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      varOnlyLoadedInArms v arms = true →
      firstNilArm d arms = some eNil →
      varOnlyLoadedIn v eNil = true
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hV, hNil => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstNilArm at hNil
    split at hNil
    · next hIs =>
      injection hNil with hEq; subst hEq
      have hEmpty : p.bindingNames = [] := by
        cases p with
        | wildcard => simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [Aiur.Generic.Pattern.bindingNames]
              | cons _ _ => simp [isNilArmPat] at hIs
            | cons _ _ => simp [isNilArmPat] at hIs
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIs
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIs
      rcases hV.1 with hmem | hok
      · rw [hEmpty] at hmem; simp at hmem
      · exact hok
    · exact varOnlyLoadedIn_firstNilArm hV.2 hNil

private theorem varOnlyLoadedIn_firstConsArm {d : WitnessIO.DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      varOnlyLoadedInArms v arms = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      (p0.bindingNames ++ p1.bindingNames).contains v = true ∨ varOnlyLoadedIn v eCons = true
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hV, hCons => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstConsArm at hCons
    cases hm : matchConsArmPat d p with
    | none =>
      rw [hm] at hCons
      exact varOnlyLoadedIn_firstConsArm hV.2 hCons
    | some pp =>
      rw [hm] at hCons
      rcases pp with ⟨q0, q1⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      have hNames : p.bindingNames = q0.bindingNames ++ q1.bindingNames := by
        cases p with
        | wildcard =>
          simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩; simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [matchConsArmPat] at hm
              | cons a0 as1 =>
                cases as1 with
                | nil => simp [matchConsArmPat] at hm
                | cons a1 as2 =>
                  cases as2 with
                  | nil =>
                    simp only [matchConsArmPat] at hm
                    split at hm
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      rcases hm with ⟨rfl, rfl⟩
                      simp [Aiur.Generic.Pattern.bindingNames]
                    · cases hm
                  | cons _ _ => simp [matchConsArmPat] at hm
            | cons _ _ => simp [matchConsArmPat] at hm
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm
      rw [← hNames]
      exact hV.1

omit [DecidableEq F] in
private theorem qualifyExprF_letE (q : String) (v b : Expr) :
    qualifyExprF F (letE q v b) =
      .letValue (.bind q) (qualifyExprF F v) (qualifyExprF F b) := by
  simp [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map]

private theorem wrapConsPat_bind_plain {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {q0 bNm rNm : String} {body' : Expr}
    {vB res : SourceValue F} {hOpt hOpt' : Heap F}
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat (.bind q0) .wildcard true bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth [] ((q0, vB) :: localsOpt)
      (qualifyExprF F body') hOpt res hOpt' := by
  unfold wrapConsPat at ev
  cases body' with
  | var x =>
    dsimp only at ev
    cases hxq : (x == q0) with
    | true =>
      rw [hxq] at ev
      simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      have hxEq : x = q0 := beq_iff_eq.mp hxq
      subst hxEq
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact EvalExprN.var (by simp [List.find?])
    | false =>
      rw [hxq] at ev; simp only [Bool.false_eq_true, ↓reduceIte] at ev
      rw [qualifyExprF_letE] at ev
      obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact evB
  | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
  | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
  | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
  | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
    dsimp only at ev
    rw [qualifyExprF_letE] at ev
    obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
    obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
    rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
    exact evB

/-- Unwrap `wrapConsPat` on an `EvalExprN` derivation, exposing the exact `body'` derivation
with `p0`/`p1` bindings installed in `localsOpt1` (and `.store` applied to `rNm` iff `p1 = .bind q1`
and `useLM = false`). -/
private theorem wrapConsPat_backward {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {p0 p1 : Pat} {useLM : Bool}
    {bNm rNm : String} {body' : Expr} {vB vR res : SourceValue F} {hOpt hOpt' : Heap F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hrZbs : isZbsName rNm = true)
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (hr : localsOpt.find? (·.1 == rNm) = some (rNm, vR))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat p0 p1 useLM bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth []
      (consOptLocals p0 p1 useLM vB vR hOpt.length localsOpt)
      (qualifyExprF F body')
      (consOptHeap p1 useLM hOpt vR)
      res hOpt' := by
  cases p0 with
  | wildcard =>
    cases p1 with
    | wildcard => exact ev
    | bind q1 =>
      cases useLM with
      | true => exact ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q1 (.store (vE rNm)) body')) hOpt res hOpt' at ev
        dsimp only [consOptLocals, consOptHeap]
        rw [qualifyExprF_letE] at ev
        obtain ⟨vPtr, h1m, evStore, evB⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv evV
        rw [hr] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | bind q0 =>
    cases p1 with
    | wildcard => exact wrapConsPat_bind_plain (rNm := rNm) hb ev
    | bind q1 =>
      cases useLM with
      | true => exact wrapConsPat_bind_plain (rNm := rNm) hb ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q0 (vE bNm) (letE q1 (.store (vE rNm)) body'))) hOpt res hOpt' at ev
        dsimp only [consOptLocals, consOptHeap]
        rw [qualifyExprF_letE, qualifyExprF_letE] at ev
        obtain ⟨v0, h1m, ev0, evRest⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨hfind0, rfl⟩ := evalExprN_var_inv ev0
        rw [hb] at hfind0; injection hfind0 with hp0; injection hp0 with _ hv0Eq; subst hv0Eq
        obtain ⟨vPtr, h2m, evStore, evB⟩ := evalExprN_let_bind_inv evRest
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind1, rfl⟩ := evalExprN_var_inv evV
        have hne0r : q0 ≠ rNm := by
          intro heq; simp only [isSimpleByteListPat] at h0; rw [heq, hrZbs] at h0; cases h0
        simp only [List.find?, beq_eq_false_iff_ne.mpr hne0r] at hfind1
        rw [hr] at hfind1; injection hfind1 with hp1; injection hp1 with _ hv1Eq; subst hv1Eq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
  | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
    simp [isSimpleByteListPat] at h0

omit [DecidableEq F] in
private theorem StreamEnvRel.extend_cons {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {p0 p1 : Pat} {useLM : Bool}
    {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hNe01 : simpleByteListPatsNe p0 p1)
    (hrOpt : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hgetOrig : hOrig[tailAddr]? = some vTailOrig)
    (hdl : WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    let bound := p0.bindingNames ++ p1.bindingNames
    let stepped1 := dropBoundStepped bound stepped
    let loadMap0 := dropBoundLoadMap bound loadMap
    let loadMap1 := match p1 with
      | .bind q1 => if useLM then (q1, zbsRestVar k) :: loadMap0 else loadMap0
      | _ => loadMap0
    StreamEnvRel d enums c stepped1 loadMap1
      (consAbsEnvPrefix d p0 p1 ++ env)
      (consOptHeap p1 useLM hOpt rVal) hOrig
      (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
        localsOrig) := by
  dsimp only
  have hExtOpt : Heap.Extends hOpt (consOptHeap p1 useLM hOpt rVal) := by
    cases p1 <;> cases useLM <;> first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
  have hM := h.mono hExtOpt (Heap.Extends.refl _)
  have hbs1 : ByteStreamRel (consOptHeap p1 useLM hOpt rVal) rest rVal := hbs.mono hExtOpt
  have hNotZbsP1 : ∀ q1, p1 = .bind q1 → !isZbsName q1 = true := by
    intro q1 heq; subst heq; simpa [isSimpleByteListPat] using h1
  have hFindZbs : ∀ z, isZbsName z = true →
      (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == z) =
      localsOpt.find? (·.1 == z) := by
    intro z hz
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard => cases useLM <;> rfl
      | bind q1 =>
        cases useLM with
        | true => rfl
        | false =>
          have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
          simp [consOptLocals, beq_eq_false_iff_ne.mpr hne1]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      have hne0 : q0 ≠ z := fun he => by simp only [isSimpleByteListPat] at h0; rw [he, hz] at h0; cases h0
      cases p1 with
      | wildcard =>
        cases useLM <;> simp [consOptLocals, beq_eq_false_iff_ne.mpr hne0]
      | bind q1 =>
        have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
        cases useLM with
        | true => simp [consOptLocals, beq_eq_false_iff_ne.mpr hne0]
        | false => simp [consOptLocals, List.find?, beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne0]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  have hSkipOrig : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == x) =
      localsOrig.find? (·.1 == x) := by
    intro x hnc
    apply find?_append_left_of_not_mem
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      rw [← consArmBinds_names p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) h0 h1]
      exact List.mem_map.mpr ⟨pair, hmem, heq⟩
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  have hSkipEnv : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consAbsEnvPrefix d p0 p1 ++ env).lookup x = env.lookup x := by
    intro x hnc
    apply lookup_append_left_of_not_mem
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      cases p0 with
      | wildcard =>
        cases p1 with
        | wildcard => simp [consAbsEnvPrefix] at hmem
        | bind q1 =>
          simp [consAbsEnvPrefix, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | bind q0 =>
        cases p1 with
        | wildcard =>
          simp [consAbsEnvPrefix, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | bind q1 =>
          simp [consAbsEnvPrefix, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          rcases hmem with rfl | rfl
          · exact Or.inl heq.symm
          · exact Or.inr heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => hM.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := ?_
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro q rn hm
    cases p1 with
    | bind q1 =>
      cases useLM with
      | true =>
        simp only [↓reduceIte, List.mem_cons] at hm
        rcases hm with heq | hrest
        · injection heq with hq hr; subst hq hr
          exact ⟨hNotZbsP1 q rfl, k, hk, rfl⟩
        · exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hrest)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | wildcard => exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
  · intro x t vOpt hxZbs hlm henv hopt
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals] at hopt
        dsimp only [consAbsEnvPrefix] at henv
        dsimp only [consOptHeap] at hM ⊢
        simp only [Aiur.Generic.Pattern.bindingNames, List.append_nil] at hlm
        rw [lookup_dropBoundLoadMap] at hlm
        simp only [List.contains_nil, Bool.not_false, ↓reduceIte] at hlm
        simp only [List.nil_append] at henv
        simpa [consArmBinds] using hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        cases useLM with
        | true =>
          dsimp only [consOptLocals] at hopt
          dsimp only [consOptHeap] at hM ⊢
          simp only [↓reduceIte, List.lookup] at hlm
          cases hxq1 : (x == q1) with
          | true => rw [hxq1] at hlm; simp at hlm
          | false =>
            rw [hxq1] at hlm; dsimp only at hlm
            have hne1 : x ≠ q1 := beq_eq_false_iff_ne.mp hxq1
            rw [lookup_dropBoundLoadMap] at hlm
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hne1]
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            exact hM.regular x t vOpt hxZbs hlm henv hopt
        | false =>
          dsimp only [consOptLocals] at hopt
          dsimp only [consOptHeap] at hM hbs1 ⊢
          by_cases hxq1 : x = q1
          · subst hxq1
            dsimp only [consAbsEnvPrefix] at henv
            simp only [List.nil_append, List.cons_append, List.lookup, beq_self_eq_true,
              Option.some.injEq] at henv
            subst henv
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
            · simp [consArmBinds]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type hbs
              have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type hdl
              refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum]) ?_
                hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
              simp [rewriteCoreTy, hTyR]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type hbs
              exact ValHasAbsTy.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq1]
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne1'] at hopt
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            simp only [Bool.false_eq_true, ↓reduceIte] at hlm
            rw [lookup_dropBoundLoadMap] at hlm
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals] at hopt
        dsimp only [consOptHeap] at hM ⊢
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix] at henv
          simp only [List.append_nil, List.cons_append, List.lookup, beq_self_eq_true,
            Option.some.injEq] at henv
          subst henv
          simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
            true_and] at hopt
          subst hopt
          exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .pf (by simp [Value.pointerFree])⟩
        · have hne0' : q0 ≠ x := Ne.symm hxq0
          have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.wildcard Nat).bindingNames).contains x = false := by
            simp [Aiur.Generic.Pattern.bindingNames, hxq0]
          simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
          rw [hSkipEnv x hnc] at henv
          rw [hSkipOrig x hnc]
          rw [lookup_dropBoundLoadMap] at hlm
          simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
          exact hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        dsimp only [simpleByteListPatsNe] at hNe01
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix] at henv
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at henv
          subst henv
          have hne10 : q1 ≠ x := Ne.symm hNe01
          cases useLM with
          | true =>
            dsimp only [consOptLocals] at hopt
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .pf (by simp [Value.pointerFree])⟩
          | false =>
            dsimp only [consOptLocals] at hopt
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne10, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq, true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .pf (by simp [Value.pointerFree])⟩
        · by_cases hxq1 : x = q1
          · subst hxq1
            cases useLM with
            | true =>
              simp only [↓reduceIte, List.lookup, beq_self_eq_true] at hlm
              cases hlm
            | false =>
              dsimp only [consOptLocals] at hopt
              dsimp only [consAbsEnvPrefix] at henv
              dsimp only [consOptHeap] at hbs1 ⊢
              have hne01' : q0 ≠ x := hNe01
              simp only [List.cons_append, List.nil_append, List.lookup,
                beq_eq_false_iff_ne.mpr hxq0, beq_self_eq_true, Option.some.injEq] at henv
              subst henv
              simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                true_and] at hopt
              subst hopt
              refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
              · simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hne01']
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type hbs
                have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type hdl
                refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum]) ?_
                  hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
                simp [rewriteCoreTy, hTyR]
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type hbs
                exact ValHasAbsTy.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne0' : q0 ≠ x := Ne.symm hxq0
            have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq0, hxq1]
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            cases useLM with
            | true =>
              dsimp only [consOptLocals] at hopt
              dsimp only [consOptHeap] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [↓reduceIte, List.lookup, beq_eq_false_iff_ne.mpr hxq1] at hlm
              rw [lookup_dropBoundLoadMap] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
            | false =>
              dsimp only [consOptLocals] at hopt
              dsimp only [consOptHeap] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne1',
                beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [Bool.false_eq_true, ↓reduceIte] at hlm
              rw [lookup_dropBoundLoadMap] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped] at hst
    cases hbc : (p0.bindingNames ++ p1.bindingNames).contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k', _, rfl, rfl⟩ := hM.stepped_fresh sv bn rn (lookup_mem hst)
      obtain ⟨b', rest', rVal', tailAddr', vTailOrig', hb', hr', hbs', hs', hget', hdl'⟩ :=
        hM.stepped_ok sv (zbsByteVar k') (zbsRestVar k') hst
      refine ⟨b', rest', rVal', tailAddr', vTailOrig', ?_, ?_, hbs', ?_, hget', hdl'⟩
      · rw [hFindZbs _ (isZbsName_zbsByteVar k')]; exact hb'
      · rw [hFindZbs _ (isZbsName_zbsRestVar k')]; exact hr'
      · rw [hSkipOrig sv hbc]; exact hs'
  · intro q rn hlm
    have hOld : ∀ hlm0 : (dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup q = some rn,
        (consAbsEnvPrefix d p0 p1 ++ env).lookup q = some (.ptr (.enum d.enumName)) ∧
        ∃ rest' rVal' tailAddr' vTailOrig',
          (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == rn) =
            some (rn, rVal') ∧
          ByteStreamRel (consOptHeap p1 useLM hOpt rVal) rest' rVal' ∧
          (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == q) =
            some (q, .ptr (.enum (qualified d.enumName)) tailAddr') ∧
          hOrig[tailAddr']? = some vTailOrig' ∧
          WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest' vTailOrig' := by
      intro hlm0
      rw [lookup_dropBoundLoadMap] at hlm0
      cases hbc : (p0.bindingNames ++ p1.bindingNames).contains q with
      | true => rw [hbc] at hlm0; simp at hlm0
      | false =>
        simp only [hbc, Bool.not_false, ↓reduceIte] at hlm0
        obtain ⟨_, k', _, rfl⟩ := hM.loadMap_fresh q rn (lookup_mem hlm0)
        obtain ⟨henv', rest', rVal', tailAddr', vTailOrig', hr', hbs', hq', hget', hdl'⟩ :=
          hM.loadMap_ok q (zbsRestVar k') hlm0
        refine ⟨by rw [hSkipEnv q hbc]; exact henv', rest', rVal', tailAddr', vTailOrig',
          by rw [hFindZbs _ (isZbsName_zbsRestVar k')]; exact hr', hbs',
          by rw [hSkipOrig q hbc]; exact hq', hget', hdl'⟩
    cases p1 with
    | wildcard => exact hOld hlm
    | bind q1 =>
      cases useLM with
      | false => exact hOld hlm
      | true =>
        simp only [↓reduceIte, List.lookup] at hlm
        cases hqq1 : (q == q1) with
        | true =>
          rw [hqq1] at hlm; injection hlm with hrEq; subst hrEq
          have hqEq : q = q1 := beq_iff_eq.mp hqq1
          subst hqEq
          refine ⟨?_, rest, rVal, tailAddr, vTailOrig,
            by rw [hFindZbs _ (isZbsName_zbsRestVar k)]; exact hrOpt, hbs1, ?_, hgetOrig, hdl⟩
          · cases p0 with
            | wildcard => simp [consAbsEnvPrefix]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe] at hNe01
              simp [consAbsEnvPrefix, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hNe01)]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
          · cases p0 with
            | wildcard => simp [consArmBinds]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe] at hNe01
              simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hNe01]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
        | false =>
          rw [hqq1] at hlm; exact hOld hlm
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1

/-- World bridge linking a `rewriteByteListProgram d prog` execution world `worldOpt` back to
the original `prog` execution world `worldOrig`. -/
structure StreamWorldBridge (prog : Aiur.Generic.Program Nat)
    (d : WitnessIO.DataByteListDesc) (worldOpt worldOrig : World F) : Prop where
  elig : canElimByteList d prog = true
  ixvm : WitnessIO.IxVMIOWorld worldOpt
  progOpt : ∀ f ∈ prog.functions,
    WorldHasFn worldOpt (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF F (rewriteByteListFn d f).body)
  progOrig : ∀ f ∈ prog.functions,
    ∀ {hOpt hOrig : Heap F} {argsOpt argsOrig : List (SourceValue F)},
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy d prog.enums hOpt)
        (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt →
      worldOrig.prepare (qualified f.name) argsOrig =
        .ok ([], (f.params.map Prod.fst).zip argsOrig, qualifyExprF F f.body)
  hint_typed : ∀ t c, isHintSafeTy d t = true →
    worldOpt.typed (Lower.qualifyTy t).toCore c = true →
    worldOrig.typed (Lower.qualifyTy t).toCore c = true ∧
    ConstantSafeForByteList d c ∧
    ValHasAbsTy d prog.enums ([] : Heap F) (absTyOfLower prog.enums t) (c.toValue : SourceValue F)
  ext_call : ∀ fnName args hOpt hOrig r hOpt',
    (prog.functions.find? (·.name == fnName)).isNone →
    hasDoubleColon fnName.toList = true →
    !isProgQualified fnName = true →
    (∀ a ∈ args, a.pointerFree = true) →
    EvalFn worldOpt fnName args hOpt r hOpt' →
    ∃ hOrig', EvalFn worldOrig fnName args hOrig r hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      r.pointerFree = true ∧ StreamValRel d hOpt' hOrig' r r

private theorem evalExprN_let_tuple3_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {x y z : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals
      (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ vx vy vz hm,
      EvalExprN world depth [] locals e h (.tuple [vx, vy, vz]) hm ∧
      EvalExprN world depth [] ((x, vx) :: (y, vy) :: (z, vz) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | ⟨vz, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, vz, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_call0_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) []) h r h') :
    ∃ d', d' < depth ∧ EvalFnN world d' name [] h r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs
  exact ⟨d', hlt, hcal⟩

private theorem evalExprN_call1_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {e0 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) [e0]) h r h') :
    ∃ d' v0 h1, d' < depth ∧
      EvalExprN world depth [] locals e0 h v0 h1 ∧
      EvalFnN world d' name [v0] h1 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0
  exact ⟨d', _, _, hlt, h0, hcal⟩

private theorem evalExprN_call2_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 h2, d' < depth ∧
      EvalExprN world depth [] locals e0 h v0 h1 ∧
      EvalExprN world depth [] locals e1 h1 v1 h2 ∧
      EvalFnN world d' name [v0, v1] h2 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1
  exact ⟨d', _, _, _, _, hlt, h0, h1, hcal⟩

private theorem evalExprN_assertEq_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {a : Aiur.Assertion} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.builtin (.assertEq a) [e0, e1]) h r h') :
    ∃ v h1, EvalExprN world depth [] locals e0 h v h1 ∧
      EvalExprN world depth [] locals e1 h1 v h' ∧ r = .tuple [] := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2
    simp only [Builtin.apply] at happ
    obtain ⟨_, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
    subst heq
    exact ⟨_, _, ev0, ev1, rfl⟩

omit [DecidableEq F] in
private theorem streamEnvRel_init_params {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl}
    {hOpt hOrig : Heap F} :
    ∀ {params : List (String × Lower.Ty)} {argsOpt argsOrig : List (SourceValue F)},
      (params.map Prod.fst).Nodup →
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy d enums hOpt) (absTyOfLowerList enums (params.map Prod.snd)) argsOpt →
      StreamEnvRel d enums 0 [] []
        (params.map fun (nm, ty) => (nm, absTyOfLower enums ty))
        hOpt hOrig
        ((params.map Prod.fst).zip argsOpt)
        ((params.map Prod.fst).zip argsOrig) := by
  intro params argsOpt argsOrig hnd hRel hTy
  clear hnd
  refine
    { stepped_fresh := fun _ _ _ h => by cases h
      loadMap_fresh := fun _ _ h => by cases h
      regular := ?_
      stepped_ok := fun _ _ _ h => by simp [List.lookup] at h
      loadMap_ok := fun _ _ h => by simp [List.lookup] at h }
  intro x t vOpt _ _ henv hopt
  induction params generalizing argsOpt argsOrig with
  | nil => simp at henv
  | cons p rest ih =>
    rcases p with ⟨nm, pty⟩
    cases hTy with | cons ht1 htRest =>
    cases hRel with | cons hr1 hrRest =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?] at hopt ⊢
    simp only [List.map_cons, List.lookup] at henv
    by_cases hEq : nm = x
    · subst hEq
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hopt henv
      subst hopt henv
      exact ⟨_, by simp, hr1, ht1⟩
    · have hne1 : (nm == x) = false := beq_eq_false_iff_ne.mpr hEq
      have hne2 : (x == nm) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
      rw [hne1] at hopt ⊢
      rw [hne2] at henv
      exact ih hrRest htRest henv hopt

set_option maxHeartbeats 1600000 in
/-- Core inductive backward simulation for `rewriteByteListExpr`: every evaluation of the
zero-copy rewritten expression in `worldOpt` simulates back to an evaluation of the original
expression in `worldOrig`, preserving `StreamValRel` and `ValHasAbsTy`. -/
private theorem evalExprN_rewriteByteList_backward {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridge prog d worldOpt worldOrig) :
    ∀ (depth : Nat) (e : Expr)
      (stepped : List (String × String × String))
      (loadMap : List (String × String)) (c : Nat)
      (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
      (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
      (vOpt : SourceValue F) (hOpt' : Heap F),
      exprSafeForByteListElim d e = true →
      inferAbsTy? prog d env e = some tOut →
      (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
      StreamEnvRel d prog.enums c stepped loadMap env hOpt hOrig localsOpt localsOrig →
      EvalExprN worldOpt depth [] localsOpt
        (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
      ∃ vOrig hOrig',
        EvalExpr worldOrig [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧
        Heap.Extends hOrig hOrig' ∧
        StreamValRel d hOpt' hOrig' vOpt vOrig ∧
        ValHasAbsTy d prog.enums hOpt' tOut vOpt := by
  have hElig := hBridge.elig
  simp only [canElimByteList, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hElig
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDesc, hNoColD⟩, hNeCtor⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hEnumsAll⟩, _⟩, hFnsAll⟩ := hElig
  have hEnumsAll' : ∀ ed ∈ prog.enums,
      hasDoubleColon ed.name.toList = false ∧ ed.name.toList.contains '$' = false ∧
      (ed.constructors.map (·.name)).Nodup := by
    intro ed hed
    have h := List.all_eq_true.mp hEnumsAll ed hed
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1, h.1.2, namesNodup_iff_nodup.mp h.2⟩
  have hFnsAll' : ∀ f ∈ prog.functions,
      hasDoubleColon f.name.toList = false ∧
      f.typeParams.isEmpty = true ∧
      (f.params.map Prod.fst).Nodup ∧
      exprSafeForByteListElim d f.body = true ∧
      inferAbsTy? prog d (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
        some (absTyOfLower prog.enums f.result) := by
    intro f hf
    have h := List.all_eq_true.mp hFnsAll f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, namesNodup_iff_nodup.mp h.1.1.1.1.2, h.1.2, h.2⟩
  obtain ⟨hEnAnyD, hNilF, hConsF⟩ :=
    findDataByteListDesc_ctors hDesc (fun ed hed => (hEnumsAll' ed hed).2.2)
  have hEnSomeD : (prog.enums.find? (·.name == d.enumName)).isSome = true := by
    obtain ⟨ed, hed, hnm⟩ := List.any_eq_true.mp hEnAnyD
    exact List.find?_isSome.mpr ⟨ed, hed, hnm⟩
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ihDepth =>
    suffices hMain : ∀ (sz : Nat) (e : Expr), sizeOf e ≤ sz →
        ∀ (stepped : List (String × String × String))
          (loadMap : List (String × String)) (c : Nat)
          (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
          (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
          (vOpt : SourceValue F) (hOpt' : Heap F),
        exprSafeForByteListElim d e = true →
        inferAbsTy? prog d env e = some tOut →
        (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
        StreamEnvRel d prog.enums c stepped loadMap env hOpt hOrig localsOpt localsOrig →
        EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
        ∃ vOrig hOrig',
          EvalExpr worldOrig [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧
          Heap.Extends hOrig hOrig' ∧
          StreamValRel d hOpt' hOrig' vOpt vOrig ∧
          ValHasAbsTy d prog.enums hOpt' tOut vOpt by
      intro e stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt' hS hT hL hE ev
      exact hMain (sizeOf e) e (Nat.le_refl _) stepped loadMap c env tOut localsOpt localsOrig
        hOpt hOrig vOpt hOpt' hS hT hL hE ev
    intro sz
    induction sz using Nat.strongRecOn with
    | _ sz ihSz =>
      have evalList : ∀ {xs : List Expr} {ts : List ByteListAbsTy}
          {stepped : List (String × String × String)} {loadMap : List (String × String)}
          {c : Nat} {env : List (String × ByteListAbsTy)}
          {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
          {vsOpt : List (SourceValue F)} {hOpt' : Heap F},
          sizeOf xs < sz →
          exprListSafeForByteListElim d xs = true →
          inferAbsTyList? prog d env xs = some ts →
          (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true) →
          StreamEnvRel d prog.enums c stepped loadMap env hOpt hOrig localsOpt localsOrig →
          EvalArgsN worldOpt depth [] localsOpt
            ((rewriteByteListExprList d stepped loadMap c xs).1.map (qualifyExprF F))
            hOpt vsOpt hOpt' →
          ∃ vsOrig hOrig',
            EvalArgs worldOrig [] localsOrig (xs.map (qualifyExprF F)) hOrig vsOrig hOrig' ∧
            Heap.Extends hOpt hOpt' ∧
            Heap.Extends hOrig hOrig' ∧
            List.Forall₂ (StreamValRel d hOpt' hOrig') vsOpt vsOrig ∧
            List.Forall₂ (ValHasAbsTy d prog.enums hOpt') ts vsOpt := by
        intro xs
        induction xs with
        | nil =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt' _ _ hT _ _ evA
          simp only [inferAbsTyList?, Option.some.injEq] at hT; subst hT
          simp only [rewriteByteListExprList, List.map_nil] at evA
          cases evA
          exact ⟨[], hOrig, .nil, Heap.Extends.refl _, Heap.Extends.refl _, .nil, .nil⟩
        | cons x xs ihL =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt'
            hszL hS hT hL hE evA
          simp only [exprListSafeForByteListElim, Bool.and_eq_true] at hS
          simp only [inferAbsTyList?] at hT
          cases ht1 : inferAbsTy? prog d env x with
          | none => rw [ht1] at hT; simp at hT
          | some t1 =>
            rw [ht1] at hT
            cases hts : inferAbsTyList? prog d env xs with
            | none => rw [hts] at hT; simp at hT
            | some ts1 =>
              rw [hts] at hT; dsimp only at hT; simp only [Option.some.injEq] at hT; subst hT
              simp only [rewriteByteListExprList, List.map_cons] at evA
              cases evA with | cons evX evXs =>
              have hSzX : sizeOf x < sz := by simp at hszL; omega
              have hSzXs : sizeOf xs < sz := by simp at hszL; omega
              have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.1
              have hLMxs : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.2
              obtain ⟨vOrig1, hOrig1, evOrig1, extOpt1, extOrig1, hRel1, hTy1⟩ :=
                ihSz (sizeOf x) hSzX x (Nat.le_refl _) stepped loadMap c env t1
                  localsOpt localsOrig hOpt hOrig _ _ hS.1 ht1 hLMx hE evX
              have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c x).2 :=
                (rewriteByteListExpr_plain d stepped loadMap c x (exprSafeForByteListElim_plain hS.1)).2
              obtain ⟨vsOrig1, hOrig2, evOrigRest, extOpt2, extOrig2, hRelRest, hTyRest⟩ :=
                ihL hSzXs hS.2 hts hLMxs ((hE.mono extOpt1 extOrig1).weaken_c hcLe) evXs
              exact ⟨vOrig1 :: vsOrig1, hOrig2, .cons evOrig1 evOrigRest,
                extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                .cons (hRel1.mono extOpt2 extOrig2) hRelRest,
                .cons (hTy1.mono extOpt2) hTyRest⟩
      intro e hsz stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt'
        hSafe hTy hLM hEnv ev
      cases e with
      | literal n =>
        simp only [inferAbsTy?, Option.some.injEq] at hTy; subst hTy
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.field (n : F), hOrig, .literal, Heap.Extends.refl _, Heap.Extends.refl _,
          .field _, .pf (by simp [Value.pointerFree])⟩
      | var x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        have hLMNone : loadMap.lookup x = none := by
          cases hlk : loadMap.lookup x with
          | none => rfl
          | some _ =>
            have hv := hLM x (by simp [hlk])
            simp [varOnlyLoadedIn] at hv
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
        obtain ⟨vOrig, horig, hr, ht⟩ := hEnv.regular x tOut vOpt (by simpa using hSafe) hLMNone hTy hfind
        exact ⟨vOrig, hOrig, .var horig, Heap.Extends.refl _, Heap.Extends.refl _, hr, ht⟩
      | tuple xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | tuple evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA⟩ :=
            evalList hszXs hSafe hts hLM hEnv evArgs
          refine ⟨.tuple vsOrig, hOrig', .tuple evArgsO, extOpt, extOrig, .tuple hRelA, ?_⟩
          split
          · next hall =>
            exact .pf (pointerFree_tuple_iff.mpr (valHasAbsTy_all_pf hall hTyA))
          · exact .tuple hTyA
      | array xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | array evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA⟩ :=
            evalList hszXs hSafe hts hLM hEnv evArgs
          refine ⟨.tuple vsOrig, hOrig', .array evArgsO, extOpt, extOrig, .tuple hRelA, ?_⟩
          split
          · next hall =>
            exact .pf (pointerFree_tuple_iff.mpr (valHasAbsTy_all_pf hall hTyA))
          · exact .tuple hTyA
      | index x i =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | index evX hproj =>
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig _ _ hSafe htx hLM hEnv evX
          cases hRelX with
          | tuple hvsRel =>
            rename_i vsOpt vsOrig
            simp only [projectValue, pure, Except.pure, throw] at hproj
            cases hget : vsOpt[i]? with
            | none => rw [hget] at hproj; simp at hproj
            | some wOpt =>
              rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
              have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
                  List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
                  ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
                intro j
                induction j with
                | zero =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
                | succ j ihj =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons _ tl => exact ihj tl hg
              obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
              refine ⟨wOrig, hOrig', .index evXO (by simp [projectValue, hgetO, pure, Except.pure]),
                extOpt, extOrig, hRelW, ?_⟩
              cases tx with
              | pf =>
                simp only [Option.some.injEq] at hTy; subst hTy
                have hpf := pointerFree_tuple_iff.mp hTyX.pf_inv
                exact .pf (hpf wOpt (List.mem_of_getElem? hget))
              | tuple ts =>
                cases hTyX with | tuple htw =>
                have hgetTy : ∀ {j : Nat} {ts' : List ByteListAbsTy} {vs' : List (SourceValue F)}
                    {t' : ByteListAbsTy} {w' : SourceValue F},
                    List.Forall₂ (ValHasAbsTy d prog.enums hOpt') ts' vs' →
                    ts'[j]? = some t' → vs'[j]? = some w' →
                    ValHasAbsTy d prog.enums hOpt' t' w' := by
                  intro j
                  induction j with
                  | zero =>
                    intro ts' vs' t' w' h1 h2 h3
                    cases h1 with
                    | nil => simp at h2
                    | cons hd _ => simp at h2 h3; subst h2 h3; exact hd
                  | succ j ihj =>
                    intro ts' vs' t' w' h1 h2 h3
                    cases h1 with
                    | nil => simp at h2
                    | cons _ tl => exact ihj tl h2 h3
                exact hgetTy htw hTy hget
              | ptr _ | «enum» _ => simp at hTy
          | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
            simp [projectValue, throw] at hproj
          | byteList hs _ =>
            cases hs <;> simp [projectValue, throw] at hproj
      | project x i =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | project evX hproj =>
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig _ _ hSafe htx hLM hEnv evX
          cases hRelX with
          | tuple hvsRel =>
            rename_i vsOpt vsOrig
            simp only [projectValue, pure, Except.pure, throw] at hproj
            cases hget : vsOpt[i]? with
            | none => rw [hget] at hproj; simp at hproj
            | some wOpt =>
              rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
              have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
                  List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
                  ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
                intro j
                induction j with
                | zero =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
                | succ j ihj =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons _ tl => exact ihj tl hg
              obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
              refine ⟨wOrig, hOrig', .project evXO (by simp [projectValue, hgetO, pure, Except.pure]),
                extOpt, extOrig, hRelW, ?_⟩
              cases tx with
              | pf =>
                simp only [Option.some.injEq] at hTy; subst hTy
                have hpf := pointerFree_tuple_iff.mp hTyX.pf_inv
                exact .pf (hpf wOpt (List.mem_of_getElem? hget))
              | tuple ts =>
                cases hTyX with | tuple htw =>
                have hgetTy : ∀ {j : Nat} {ts' : List ByteListAbsTy} {vs' : List (SourceValue F)}
                    {t' : ByteListAbsTy} {w' : SourceValue F},
                    List.Forall₂ (ValHasAbsTy d prog.enums hOpt') ts' vs' →
                    ts'[j]? = some t' → vs'[j]? = some w' →
                    ValHasAbsTy d prog.enums hOpt' t' w' := by
                  intro j
                  induction j with
                  | zero =>
                    intro ts' vs' t' w' h1 h2 h3
                    cases h1 with
                    | nil => simp at h2
                    | cons hd _ => simp at h2 h3; subst h2 h3; exact hd
                  | succ j ihj =>
                    intro ts' vs' t' w' h1 h2 h3
                    cases h1 with
                    | nil => simp at h2
                    | cons _ tl => exact ihj tl h2 h3
                exact hgetTy htw hTy hget
              | ptr _ | «enum» _ => simp at hTy
          | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
            simp [projectValue, throw] at hproj
          | byteList hs _ =>
            cases hs <;> simp [projectValue, throw] at hproj
      | store x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          obtain ⟨uOpt, hOpt1, evX, rfl, rfl⟩ := evalExprN_store_inv ev
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨uOrig, hOrig1, evXO, extOpt1, extOrig1, hRelU, hTyU⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig uOpt hOpt1 hSafe htx hLM hEnv evX
          have hno : coreTyNoByteStream uOrig.type :=
            hRelU.orig_noByteStream (qualified_ne_byteStreamEnum d.enumName)
          have htyEq : uOpt.type = rewriteCoreTy d uOrig.type := hRelU.type_eq
          have hNeBS : uOpt.type ≠ .enum Blake3Spec.byteStreamEnum := by
            rw [htyEq]; exact rewriteCoreTy_ne_byteStreamEnum d hno
          have extOpt : Heap.Extends hOpt (hOpt1 ++ [uOpt]) := extOpt1.trans (Heap.Extends.snoc _ _)
          have extOrig : Heap.Extends hOrig (hOrig1 ++ [uOrig]) := extOrig1.trans (Heap.Extends.snoc _ _)
          refine ⟨.ptr uOrig.type hOrig1.length, hOrig1 ++ [uOrig], .store evXO, extOpt, extOrig,
            .ptr hno htyEq (by simp) (by simp) rfl rfl
              (hRelU.mono (Heap.Extends.snoc _ _) (Heap.Extends.snoc _ _)),
            .ptr hNeBS (by simp) rfl (hTyU.mono (Heap.Extends.snoc _ _))⟩
      | load x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          cases tx with
          | ptr tInner =>
            simp only [Option.some.injEq] at hTy; subst hTy
            by_cases hVarX : ∃ vName, x = .var vName
            · obtain ⟨vName, rfl⟩ := hVarX
              simp only [rewriteByteListExpr] at ev
              cases hlk : loadMap.lookup vName with
              | some rNm =>
                rw [hlk] at ev
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
                obtain ⟨hfindR, rfl⟩ := evalExprN_var_inv ev
                obtain ⟨henvV, rest, rVal, tailAddr, vTailOrig, hrOpt, hbs, hfindOrig, hgetOrig, hdl⟩ :=
                  hEnv.loadMap_ok vName rNm hlk
                simp only [inferAbsTy?] at htx
                rw [henvV] at htx; injection htx with hp; injection hp with htEq; subst htEq
                rw [hrOpt] at hfindR; injection hfindR with hp2; injection hp2 with _ hrEq; subst hrEq
                refine ⟨vTailOrig, hOrig, .load (.var hfindOrig)
                    (by simp [loadValue, hgetOrig, dataByteListRel_type hdl, bind, Except.bind, pure, Except.pure]),
                  Heap.Extends.refl _, Heap.Extends.refl _, .byteList hbs hdl, .byteList hbs⟩
              | none =>
                rw [hlk] at ev
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
                obtain ⟨vPtrOpt, evV, hload⟩ := evalExprN_load_inv ev
                obtain ⟨hfindOpt, rfl⟩ := evalExprN_var_inv evV
                simp only [exprSafeForByteListElim] at hSafe
                simp only [inferAbsTy?] at htx
                obtain ⟨vPtrOrig, hfindOrig, hRelP, hTyP⟩ :=
                  hEnv.regular vName (.ptr tInner) vPtrOpt (by simpa using hSafe) hlk htx hfindOpt
                obtain ⟨tyOpt, aOpt, uOpt, rfl, hNeBS, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv
                simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
                subst hload
                cases hRelP with
                | byteList hs _ =>
                  cases hs <;> exact absurd rfl hNeBS
                | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                  rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                  exact ⟨_, hOrig, .load (.var hfindOrig)
                    (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
                    Heap.Extends.refl _, Heap.Extends.refl _, hRelU, hTyU⟩
            · rw [rewriteByteListExpr_load_nonVar d stepped loadMap c (fun vName hv => hVarX ⟨vName, hv⟩)] at ev
              have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
                intro v hv
                have := hLM v hv
                cases x with
                | var vName => exact absurd ⟨vName, rfl⟩ hVarX
                | _ => exact this
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
              obtain ⟨vPtrOpt, evX, hload⟩ := evalExprN_load_inv ev
              have hszX : sizeOf x < sz := by simp at hsz; omega
              obtain ⟨vPtrOrig, hOrig', evXO, extOpt, extOrig, hRelP, hTyP⟩ :=
                ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env (.ptr tInner)
                  localsOpt localsOrig hOpt hOrig vPtrOpt hOpt' hSafe htx hLMx hEnv evX
              obtain ⟨tyOpt, aOpt, uOpt, rfl, hNeBS, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv
              simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
              subst hload
              cases hRelP with
              | byteList hs _ =>
                cases hs <;> exact absurd rfl hNeBS
              | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                exact ⟨_, hOrig', .load evXO
                  (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
                  extOpt, extOrig, hRelU, hTyU⟩
          | pf | tuple _ | «enum» _ => simp at hTy
      | hint t k ch =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htk : inferAbsTy? prog d env k with
        | none => rw [htk] at hTy; simp at hTy
        | some tk =>
          rw [htk] at hTy
          simp only [hSafe.1, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq] at hTy
          subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | hint evK htyped =>
          have hszK : sizeOf k < sz := by simp at hsz; omega
          obtain ⟨vKOrig, hOrig', evKO, extOpt, extOrig, _, _⟩ :=
            ihSz (sizeOf k) hszK k (Nat.le_refl _) stepped loadMap c env tk
              localsOpt localsOrig hOpt hOrig _ _ hSafe.2 htk hLM hEnv evK
          rw [ty_subst_nil] at htyped
          obtain ⟨htypedO, hSafeC, hAbsC⟩ := hBridge.hint_typed t _ hSafe.1 htyped
          have hExtNil : Heap.Extends ([] : Heap F) hOpt' := ⟨hOpt', rfl⟩
          refine ⟨_, hOrig', .hint evKO ?_, extOpt, extOrig,
            constantSafeForByteList_streamValRel hSafeC, hAbsC.mono hExtNil⟩
          rwa [ty_subst_nil]
      | neg x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          cases tx with
          | pf =>
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hTy; subst hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            cases ev with | neg evX hneg =>
            have hszX : sizeOf x < sz := by simp at hsz; omega
            obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, _⟩ :=
              ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env .pf
                localsOpt localsOrig hOpt hOrig _ _ hSafe htx hLM hEnv evX
            cases hRelX with
            | field a =>
              simp only [evalNeg, Except.ok.injEq] at hneg; subst hneg
              exact ⟨.field (-a), hOrig', .neg evXO rfl, extOpt, extOrig, .field _, .pf (by simp [Value.pointerFree])⟩
            | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalNeg] at hneg
            | byteList hs _ => cases hs <;> simp [evalNeg] at hneg
          | tuple _ | ptr _ | «enum» _ => simp at hTy
      | binary op l r =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htl : inferAbsTy? prog d env l with
        | none => rw [htl] at hTy; simp at hTy
        | some tl =>
          cases htr : inferAbsTy? prog d env r with
          | none => rw [htl, htr] at hTy; simp at hTy
          | some tr =>
            rw [htl, htr] at hTy
            cases tl <;> cases tr <;> simp at hTy
            subst hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            obtain ⟨vLOpt, vROpt, hOpt1, evL, evR, hop⟩ := evalExprN_binary_inv ev
            have hszL : sizeOf l < sz := by simp at hsz; omega
            have hszR : sizeOf r < sz := by simp at hsz; omega
            have hLMl : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v l = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
            have hLMr : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v r = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
            obtain ⟨vLOrig, hOrig1, evLO, extOpt1, extOrig1, hRelL, _⟩ :=
              ihSz (sizeOf l) hszL l (Nat.le_refl _) stepped loadMap c env .pf
                localsOpt localsOrig hOpt hOrig vLOpt hOpt1 hSafe.1 htl hLMl hEnv evL
            have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c l).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c l (exprSafeForByteListElim_plain hSafe.1)).2
            obtain ⟨vROrig, hOrig2, evRO, extOpt2, extOrig2, hRelR, _⟩ :=
              ihSz (sizeOf r) hszR r (Nat.le_refl _) stepped loadMap _ env .pf
                localsOpt localsOrig hOpt1 hOrig1 vROpt hOpt' hSafe.2 htr hLMr
                ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) evR
            cases hRelL with
            | field a =>
              cases hRelR with
              | field b =>
                have hvField : ∃ y : F, vOpt = .field y := by
                  cases op with
                  | add | sub | mul => simp [evalBinOp] at hop; exact ⟨_, hop.symm⟩
                  | div =>
                    simp only [evalBinOp] at hop
                    split at hop
                    · cases hop
                    · injection hop with h; exact ⟨_, h.symm⟩
                obtain ⟨y, rfl⟩ := hvField
                exact ⟨.field y, hOrig2, .binary evLO evRO hop,
                  extOpt1.trans extOpt2, extOrig1.trans extOrig2, .field y, .pf (by simp [Value.pointerFree])⟩
              | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
              | byteList hs _ => cases hs <;> simp [evalBinOp] at hop
            | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
            | byteList hs _ => cases hs <;> simp [evalBinOp] at hop
      | builtin op xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; dsimp only at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | builtin evArgs happ =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA⟩ :=
            evalList hszXs hSafe hts hLM hEnv evArgs
          cases op with
          | ascribe tyA =>
            cases ts with
            | nil => simp at hTy
            | cons t1 ts1 =>
              cases ts1 with
              | cons _ _ => simp at hTy
              | nil =>
                simp only [Option.some.injEq] at hTy; subst hTy
                cases hTyA with | cons ht1 hnil =>
                cases hnil
                cases hRelA with | cons hr1 hnil2 =>
                cases hnil2
                simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
                exact ⟨_, hOrig', .builtin evArgsO rfl, extOpt, extOrig, hr1, ht1⟩
          | debug msg =>
            simp only [Option.some.injEq] at hTy; subst hTy
            simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
            exact ⟨.tuple [], hOrig', .builtin evArgsO rfl, extOpt, extOrig, .tuple .nil, .pf (by simp [Value.pointerFree])⟩
          | assertEq msg =>
            rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩ <;> simp at hTy
            subst hTy
            cases hTyA with | cons _ tT1 =>
            cases tT1 with | cons _ tT2 =>
            cases tT2
            cases hRelA with | cons hr1 tR1 =>
            cases tR1 with | cons hr2 tR2 =>
            cases tR2
            simp only [Builtin.apply] at happ
            obtain ⟨hpf, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
            subst heq
            obtain ⟨rfl, hpfO⟩ := hr1.pointerFree_eq hpf
            obtain ⟨rfl, _⟩ := hr2.pointerFree_eq hpf
            exact ⟨.tuple [], hOrig',
              .builtin evArgsO (by simp [Builtin.apply, Aiur.evalAssertEq_ok, hpfO]),
              extOpt, extOrig, .tuple .nil, .pf (by simp [Value.pointerFree])⟩
          | ptrEq =>
            rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩
            · simp at hTy
            · simp at hTy
            · cases t1 <;> cases t2 <;> simp at hTy
              subst hTy
              cases hTyA with | cons ht1 tT1 =>
              cases tT1 with | cons ht2 tT2 =>
              cases tT2
              cases hRelA with | cons hr1 tR1 =>
              cases tR1 with | cons hr2 tR2 =>
              cases tR2
              obtain ⟨tyOpt1, aOpt1, uOpt1, rfl, hNeBS1, _, _, _⟩ := ht1.ptr_inv
              obtain ⟨tyOpt2, aOpt2, uOpt2, rfl, hNeBS2, _, _, _⟩ := ht2.ptr_inv
              simp only [Builtin.ptrEqEval] at happ
              obtain ⟨htyEq, _, _, eqB, rfl, heqImp⟩ := happ
              subst htyEq
              cases hr1 with
              | byteList hs _ => cases hs <;> exact absurd rfl hNeBS1
              | ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1 =>
                cases hr2 with
                | byteList hs _ => cases hs <;> exact absurd rfl hNeBS2
                | ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2 =>
                  have htyOrigEq := rewriteCoreTy_inj d hno1 hno2 (hty1.symm.trans hty2)
                  subst htyOrigEq
                  have ha1Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR1).1
                  have ha2Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR2).1
                  refine ⟨.field (if eqB then 1 else 0), hOrig',
                    .builtin evArgsO ⟨rfl, ha1Lt, ha2Lt, eqB, rfl, fun heqT => ?_⟩,
                    extOpt, extOrig, .field _, .pf (by simp [Value.pointerFree])⟩
                  exact StreamValRel.heapValueEq
                    (.ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1)
                    (.ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2)
                    (heqImp heqT)
            · simp at hTy
      | construct nm targs ctor xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases hta : (targs != some []) with
        | true => rw [hta] at hTy; simp at hTy
        | false =>
          rw [hta] at hTy; simp only [Bool.false_eq_true, ite_false] at hTy
          have htargsEq : targs = some [] := by simpa using hta
          subst htargsEq
          cases hts : inferAbsTyList? prog d env xs with
          | none => rw [hts] at hTy; simp at hTy
          | some ts =>
            rw [hts] at hTy; dsimp only at hTy
            by_cases hnmD : nm = d.enumName
            · subst hnmD
              simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true,
                Bool.or_eq_true, beq_iff_eq] at hSafe
              rcases hSafe with ⟨hNilOrCons, hXsSafe⟩
              rcases hNilOrCons with ⟨rfl, hEmpty⟩ | ⟨rfl, hLen2⟩
              · have hXsNil : xs = [] := List.isEmpty_iff.mp hEmpty
                subst hXsNil
                simp only [inferAbsTyList?, Option.some.injEq] at hts; subst hts
                simp only [hNilF, absTyOfLowerList, beq_self_eq_true, ↓reduceIte,
                  Option.some.injEq] at hTy; subst hTy
                rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
                simp only [beq_self_eq_true, List.isEmpty_nil, Bool.and_self,
                  ↓reduceIte, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev ⊢
                have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
                rw [hqNil] at ev
                obtain ⟨_, _, hcal⟩ := evalExprN_call0_inv_z ev
                obtain ⟨extOpt, hBS⟩ := WitnessIO.ixvmIo_stream_nil_sound hBridge.ixvm hcal.toEvalFn
                refine ⟨.construct (qualified d.enumName) d.nilCtor [], hOrig, ?_,
                  extOpt, Heap.Extends.refl _, .byteList hBS .nil, .byteList hBS⟩
                have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
                  simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon hNoColD]
                rw [← hinst]
                exact .construct .nil
              · rcases xs with _ | ⟨eB, _ | ⟨eTail, _ | _⟩⟩ <;> simp at hLen2
                simp only [hConsF] at hTy
                have hAbsC : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
                    [.pf, .ptr (.enum d.enumName)] := by
                  simp [absTyOfLowerList, absTyOfLower, hEnAnyD]
                rw [hAbsC] at hTy
                split at hTy
                · next htsEq =>
                  simp only [Option.some.injEq] at hTy; subst hTy
                  have htsEq' : ts = [.pf, .ptr (.enum d.enumName)] := beq_iff_eq.mp htsEq
                  subst htsEq'
                  simp only [inferAbsTyList?] at hts
                  cases htB : inferAbsTy? prog d env eB with
                  | none => rw [htB] at hts; simp at hts
                  | some tB =>
                    cases htT : inferAbsTy? prog d env eTail with
                    | none => rw [htB, htT] at hts; simp at hts
                    | some tT =>
                      rw [htB, htT] at hts
                      simp only [Option.some.injEq, List.cons.injEq, and_true] at hts
                      rcases hts with ⟨rfl, rfl⟩
                      simp only [exprListSafeForByteListElim, Bool.and_true, Bool.and_eq_true] at hXsSafe
                      have hLMb : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eB = true := by
                        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.1
                      have hLMt : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eTail = true := by
                        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.2
                      have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
                      have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
                        simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon hNoColD]
                      by_cases hStTail : ∃ eT, eTail = .store eT
                      · obtain ⟨eT, rfl⟩ := hStTail
                        have hRWConsSt : (rewriteByteListExpr d stepped loadMap c
                            (.construct d.enumName (some []) d.consCtor [eB, .store eT])).1 =
                            callE "IxVMIO::stream_cons"
                              [(rewriteByteListExpr d stepped loadMap c eB).1,
                               (rewriteByteListExpr d stepped loadMap
                                 (rewriteByteListExpr d stepped loadMap c eB).2 eT).1] := by
                          rw [rewriteByteListExpr.eq_def]; dsimp only
                          simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                        rw [hRWConsSt] at ev
                        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                        obtain ⟨_, vBOpt, vTOpt, hOpt1, hOpt2, _, evB, evT, hcal⟩ := evalExprN_call2_inv_z ev
                        have hszB : sizeOf eB < sz := by simp at hsz; omega
                        have hszT : sizeOf eT < sz := by simp at hsz; omega
                        simp only [exprSafeForByteListElim] at hXsSafe
                        simp only [inferAbsTy?] at htT
                        cases htT0 : inferAbsTy? prog d env eT with
                        | none => rw [htT0] at htT; simp at htT
                        | some tT0 =>
                          rw [htT0] at htT; simp only [Option.some.injEq, ByteListAbsTy.ptr.injEq] at htT
                          subst htT
                          obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _⟩ :=
                            ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                              localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 htB hLMb hEnv evB
                          have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                            (rewriteByteListExpr_plain d stepped loadMap c eB
                              (exprSafeForByteListElim_plain hXsSafe.1)).2
                          obtain ⟨vTOrig, hOrig2, evTO, extOpt2, extOrig2, hRelT, hTyT⟩ :=
                            ihSz (sizeOf eT) hszT eT (Nat.le_refl _) stepped loadMap _ env (.enum d.enumName)
                              localsOpt localsOrig hOpt1 hOrig1 vTOpt hOpt2 hXsSafe.2 htT0 hLMt
                              ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) evT
                          obtain ⟨bs0, hBS0⟩ := hTyT.byteList_inv
                          have hPtrBS : ∃ addr, vTOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                            cases hBS0 <;> exact ⟨_, rfl⟩
                          obtain ⟨addr, rfl⟩ := hPtrBS
                          obtain ⟨bs, hBS, hDL⟩ := hRelT.byteStream_inv
                          obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                            WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                          have hVBOrig : vBOrig = .field (b.toNat : F) := by
                            cases hRelB with
                            | field _ => rfl
                            | byteList hs _ => cases hs
                          subst hVBOrig
                          have hDL' : WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                              (hOrig2 ++ [vTOrig]) (b :: bs)
                              (.construct (qualified d.enumName) d.consCtor
                                [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) hOrig2.length]) :=
                            .cons (by simp) (hDL.mono (Heap.Extends.snoc _ _))
                          refine ⟨_, hOrig2 ++ [vTOrig], ?_,
                            (extOpt1.trans extOpt2).trans extOpt3,
                            (extOrig1.trans extOrig2).trans (Heap.Extends.snoc _ _),
                            .byteList hBS' hDL', .byteList hBS'⟩
                          dsimp only [Option.map, List.map]
                          have hTyO : vTOrig.type = .enum (qualified d.enumName) := dataByteListRel_type hDL
                          have hEv := EvalExpr.construct (name := qualifyName d.enumName) (args := some [])
                            (ctor := d.consCtor) (.cons evBO (.cons (.store evTO) .nil))
                          simpa only [hinst, hTyO, qualifyExprF] using hEv
                      · have hRWCons : (rewriteByteListExpr d stepped loadMap c
                            (.construct d.enumName (some []) d.consCtor [eB, eTail])).1 =
                            callE "IxVMIO::stream_cons"
                              [(rewriteByteListExpr d stepped loadMap c eB).1,
                               .load (rewriteByteListExpr d stepped loadMap
                                 (rewriteByteListExpr d stepped loadMap c eB).2 eTail).1] := by
                          cases eTail with
                          | store eT => exact absurd ⟨eT, rfl⟩ hStTail
                          | _ =>
                            rw [rewriteByteListExpr.eq_def]; dsimp only
                            simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                        rw [hRWCons] at ev
                        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                        obtain ⟨_, vBOpt, uTailOpt, hOpt1, hOpt2, _, evB, evLoadT, hcal⟩ :=
                          evalExprN_call2_inv_z ev
                        obtain ⟨vPtrOpt, evTail, hloadT⟩ := evalExprN_load_inv evLoadT
                        have hszB : sizeOf eB < sz := by simp at hsz; omega
                        have hszT : sizeOf eTail < sz := by simp at hsz; omega
                        obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _⟩ :=
                          ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                            localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 htB hLMb hEnv evB
                        have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                          (rewriteByteListExpr_plain d stepped loadMap c eB
                            (exprSafeForByteListElim_plain hXsSafe.1)).2
                        obtain ⟨vPtrOrig, hOrig2, evTO, extOpt2, extOrig2, hRelPtr, hTyPtr⟩ :=
                          ihSz (sizeOf eTail) hszT eTail (Nat.le_refl _) stepped loadMap _ env (.ptr (.enum d.enumName))
                            localsOpt localsOrig hOpt1 hOrig1 vPtrOpt hOpt2 hXsSafe.2 htT hLMt
                            ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) evTail
                        obtain ⟨tyOpt, aOpt, uOpt, rfl, hNeBS, hgetOpt, htyOpt, hTyU⟩ := hTyPtr.ptr_inv
                        simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hloadT
                        subst hloadT
                        cases hRelPtr with
                        | byteList hs _ => cases hs <;> exact absurd rfl hNeBS
                        | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                          rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                          obtain ⟨bs0, hBS0⟩ := hTyU.byteList_inv
                          have hPtrBS : ∃ addr, uOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                            cases hBS0 <;> exact ⟨_, rfl⟩
                          obtain ⟨addr, rfl⟩ := hPtrBS
                          obtain ⟨bs, hBS, hDL⟩ := hRelU.byteStream_inv
                          obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                            WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                          have hVBOrig : vBOrig = .field (b.toNat : F) := by
                            cases hRelB with
                            | field _ => rfl
                            | byteList hs _ => cases hs
                          subst hVBOrig
                          have hTyOrigEq : _ = Aiur.Ty.enum (qualified d.enumName) :=
                            htyOrig.symm.trans (dataByteListRel_type hDL)
                          rw [hTyOrigEq] at evTO
                          have hDL' : WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                              hOrig2 (b :: bs)
                              (.construct (qualified d.enumName) d.consCtor
                                [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) _]) :=
                            .cons hgetOrig hDL
                          refine ⟨_, hOrig2, ?_,
                            (extOpt1.trans extOpt2).trans extOpt3, extOrig1.trans extOrig2,
                            .byteList hBS' hDL', .byteList hBS'⟩
                          dsimp only [Option.map, List.map]
                          have hEv := EvalExpr.construct (name := qualifyName d.enumName) (args := some [])
                            (ctor := d.consCtor) (.cons evBO (.cons evTO .nil))
                          simpa only [hinst, qualifyExprF] using hEv
                · cases hTy
            · simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_eq_true, ite_false,
                Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSafe
              obtain ⟨⟨⟨_, hneQ⟩, hNoDol⟩, hXsSafe⟩ := hSafe
              rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
              simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_and,
                Bool.false_eq_true, ite_false, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                List.map_map, Function.comp_def] at ev ⊢
              obtain ⟨vsOpt, evArgs, rfl⟩ := evalExprN_construct_inv ev
              have hszXs : sizeOf xs < sz := by simp at hsz; omega
              obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA⟩ :=
                evalList hszXs hXsSafe hts hLM hEnv evArgs
              have hQNe := qualifyName_ne_of_safe hnmD hneQ hNoDol
              have hinst : instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              dsimp only [Option.map, List.map]
              refine ⟨.construct (qualifyName nm) ctor vsOrig, hOrig', ?_, extOpt, extOrig,
                .construct hQNe.1 hQNe.2 hRelA, ?_⟩
              · have hEv := EvalExpr.construct (name := qualifyName nm) (args := some [])
                  (ctor := ctor) evArgsO
                have hmap : List.map (qualifyExprF F) xs =
                    List.map (fun x => Aiur.Generic.Expr.map Nat.cast (qualifyExpr x)) xs := rfl
                simpa only [hinst, hmap] using hEv
              · cases hF : findEnumCtorFields prog.enums nm ctor with
                | some fields =>
                  rw [hF] at hTy; dsimp only at hTy
                  split at hTy
                  · next htsEq =>
                    simp only [Option.some.injEq] at hTy; subst hTy
                    have htsEq' : ts = absTyOfLowerList prog.enums fields := beq_iff_eq.mp htsEq
                    subst htsEq'
                    unfold findEnumCtorFields at hF
                    cases hed : prog.enums.find? (·.name == nm) with
                    | none => rw [hed] at hF; simp at hF
                    | some ed =>
                      rw [hed] at hF; dsimp only at hF
                      cases hc : ed.constructors.find? (·.name == ctor) with
                      | none => rw [hc] at hF; simp at hF
                      | some ctorDecl =>
                        rw [hc] at hF; simp only [Option.some.injEq] at hF; subst hF
                        have hEdNm : ed.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hed)
                        have hNoColNm : hasDoubleColon nm.toList = false := by
                          rw [← hEdNm]; exact (hEnumsAll' ed (List.mem_of_find?_eq_some hed)).1
                        rw [qualifyName_eq_qualified_of_noColon hNoColNm]
                        exact .enum hnmD hed hc hTyA
                  · cases hTy
                | none =>
                  rw [hF] at hTy; dsimp only at hTy
                  split at hTy
                  · next hcond =>
                    simp only [Option.some.injEq] at hTy; subst hTy
                    simp only [Bool.and_eq_true] at hcond
                    exact .pf (pointerFree_construct_iff.mpr (valHasAbsTy_all_pf hcond.2 hTyA))
                  · cases hTy
      | call nm targs xs =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true, beq_iff_eq] at hSafe
        obtain ⟨rfl, hXsSafe⟩ := hSafe
        simp only [inferAbsTy?, bne_self_eq_false, Bool.false_eq_true, ite_false] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; dsimp only at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          obtain ⟨d', vsOpt, hOpt1, hlt, evArgs, hcal⟩ := evalExprN_call_inv ev
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig1, evArgsO, extOpt1, extOrig1, hRelA, hTyA⟩ :=
            evalList hszXs hXsSafe hts hLM hEnv evArgs
          cases hfn : prog.functions.find? (·.name == nm) with
          | some fnDecl =>
            rw [hfn] at hTy; dsimp only at hTy
            split at hTy
            · next htsEq =>
              simp only [Option.some.injEq] at hTy; subst hTy
              have htsEq' : ts = absTyOfLowerList prog.enums (fnDecl.params.map Prod.snd) := beq_iff_eq.mp htsEq
              subst htsEq'
              have hFnMem : fnDecl ∈ prog.functions := List.mem_of_find?_eq_some hfn
              have hFnNm : fnDecl.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hfn)
              subst hFnNm
              obtain ⟨hNoColF, _, hParamNd, hBodySafe, hBodyTy⟩ := hFnsAll' fnDecl hFnMem
              rw [qualifyName_eq_qualified_of_noColon hNoColF] at hcal ⊢
              have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d fnDecl).body) = true := by
                rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
                exact (rewriteByteListExpr_plain d [] [] 0 fnDecl.body
                  (exprSafeForByteListElim_plain hBodySafe)).1
              obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt fnDecl hFnMem) hPlainBody hcal
              have hEnvInit := streamEnvRel_init_params hParamNd hRelA hTyA
              obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                ihDepth d' hlt fnDecl.body [] [] 0
                  (fnDecl.params.map fun (pnm, pty) => (pnm, absTyOfLower prog.enums pty))
                  (absTyOfLower prog.enums fnDecl.result)
                  ((fnDecl.params.map Prod.fst).zip vsOpt)
                  ((fnDecl.params.map Prod.fst).zip vsOrig)
                  hOpt1 hOrig1 vOpt hOpt' hBodySafe hBodyTy
                  (fun _ hv => by simp [List.lookup] at hv) hEnvInit evBody
              have hEvalFnO : EvalFn worldOrig (qualified fnDecl.name) vsOrig hOrig1 vOrig hOrig2 :=
                .intro (hBridge.progOrig fnDecl hFnMem hRelA hTyA) evBodyO
              refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes⟩
              have hinstQ : instanceName [] (qualified fnDecl.name) (some []) = qualified fnDecl.name := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              exact .call evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstQ])
            · cases hTy
          | none =>
            rw [hfn] at hTy; dsimp only at hTy
            split at hTy
            · next hcond =>
              simp only [Option.some.injEq] at hTy; subst hTy
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨hCol, hNotProg⟩, hAllPf⟩ := hcond
              rw [qualifyName_eq_self_of_colon hCol] at hcal ⊢
              have hPfArgs : ∀ a ∈ vsOpt, a.pointerFree = true := valHasAbsTy_all_pf hAllPf hTyA
              have hArgsEq : vsOrig = vsOpt := by
                clear hcal hBridge evArgs evArgsO hTyA hAllPf
                induction hRelA with
                | nil => rfl
                | cons hd _ ih =>
                  have h1 := hd.pointerFree_eq (hPfArgs _ List.mem_cons_self)
                  rw [h1.1, ih (fun a ha => hPfArgs a (List.mem_cons_of_mem _ ha))]
              subst hArgsEq
              obtain ⟨hOrig2, hEvalFnO, extOpt2, extOrig2, hPfRes, hRelRes⟩ :=
                hBridge.ext_call nm vsOrig hOpt1 hOrig1 vOpt hOpt'
                  (by simp [hfn]) hCol (by simpa using hNotProg) hPfArgs hcal.toEvalFn
              refine ⟨vOpt, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                hRelRes, .pf hPfRes⟩
              have hinstN : instanceName [] nm (some []) = nm := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              exact .call evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstN])
            · cases hTy
      | letValue pat val body =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        obtain ⟨⟨hPatSafe, hValSafe⟩, hBodySafe⟩ := hSafe
        simp only [inferAbsTy?] at hTy
        cases htVal : inferAbsTy? prog d env val with
        | none => rw [htVal] at hTy; simp at hTy
        | some tVal =>
          rw [htVal] at hTy; dsimp only at hTy
          cases hBind : bindPatAbsTy? prog.enums pat tVal env with
          | none => rw [hBind] at hTy; simp at hTy
          | some env1 =>
            rw [hBind] at hTy; dsimp only at hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            cases ev with | letValue evVal hMatch evBody =>
            rename_i vValOpt hOpt1 bindsOpt
            have hszVal : sizeOf val < sz := by simp at hsz; omega
            have hszBody : sizeOf body < sz := by simp at hsz; omega
            have hLMval : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v val = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
            obtain ⟨vValOrig, hOrig1, evValO, extOpt1, extOrig1, hRelVal, hTyVal⟩ :=
              ihSz (sizeOf val) hszVal val (Nat.le_refl _) stepped loadMap c env tVal
                localsOpt localsOrig hOpt hOrig vValOpt hOpt1 hValSafe htVal hLMval hEnv evVal
            obtain ⟨bindsOrig, hMatchO, hRelBinds, hZbsBinds, hNamesBinds⟩ :=
              (StreamValRel.matchPattern_sim hPatSafe hRelVal).1 bindsOpt hMatch
            obtain ⟨bindsAbs, rfl, hTyBinds⟩ :=
              ValHasAbsTy.matchPattern_bind hPatSafe hTyVal hBind hMatch
            have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c val).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c val
                (exprSafeForByteListElim_plain hValSafe)).2
            have hEnv1 := ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe).extend_pat
              hRelBinds hTyBinds hZbsBinds hNamesBinds
            have hLMbody : ∀ v, ((dropBoundLoadMap pat.bindingNames loadMap).lookup v).isSome →
                varOnlyLoadedIn v body = true := by
              intro v hv
              rw [lookup_dropBoundLoadMap] at hv
              cases hct : pat.bindingNames.contains v with
              | true => rw [hct] at hv; simp at hv
              | false =>
                simp only [hct, Bool.not_false, ↓reduceIte] at hv
                have hlv := hLM v hv
                simp only [varOnlyLoadedIn, hct, Bool.false_or, Bool.and_eq_true] at hlv
                exact hlv.2
            obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
              ihSz (sizeOf body) hszBody body (Nat.le_refl _)
                (dropBoundStepped pat.bindingNames stepped)
                (dropBoundLoadMap pat.bindingNames loadMap)
                _ (bindsAbs ++ env) tOut
                (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
                hOpt1 hOrig1 vOpt hOpt' hBodySafe hTy hLMbody hEnv1 evBody
            exact ⟨vOrig, hOrig2, .letValue evValO hMatchO evBodyO,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes⟩
      | matchValue scrut arms =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        obtain ⟨⟨hScrutSafe, hArmsCond⟩, hArmsSafe⟩ := hSafe
        simp only [inferAbsTy?] at hTy
        cases htScrut : inferAbsTy? prog d env scrut with
        | none => rw [htScrut] at hTy; simp at hTy
        | some tScrut =>
          rw [htScrut] at hTy; dsimp only at hTy
          have hszScrut : sizeOf scrut < sz := by simp at hsz; omega
          have hLMscrut : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v scrut = true := by
            intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
          have hLMarms : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v arms = true := by
            intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
          by_cases hBLArms : armsMatchByteList d arms = true
          · simp only [hBLArms, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hArmsCond
            obtain ⟨hValidArms, hHasArm⟩ := hArmsCond
            have htScrutEq : tScrut = .enum d.enumName :=
              armsMatchByteList_scrutTy hEnSomeD hBLArms hValidArms hTy
            subst htScrutEq
            have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
            cases hNil : firstNilArm d arms with
            | some eNil =>
              cases hCons : firstConsArm d arms with
              | some pCons =>
                rcases pCons with ⟨p0, p1, eCons⟩
                rw [rewriteByteListExpr_matchValue_some_some d stepped loadMap c hBLArms hNil hCons] at ev
                dsimp only at ev
                simp only [callE, Lower.matchE, vE, qualifyExprF, qualifyExpr, qualifyPat,
                  Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_zero] at ev
                obtain ⟨vH, vB, vR, hOpt1, evStep, evMatch⟩ := evalExprN_let_tuple3_inv_z ev
                obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_z evStep
                obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS⟩ :=
                  ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                    localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe htScrut hLMscrut hEnv evScrut
                have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                  (rewriteByteListExpr_plain d stepped loadMap c scrut
                    (exprSafeForByteListElim_plain hScrutSafe)).2
                obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                  cases hBS0 <;> exact ⟨_, rfl⟩
                obtain ⟨addr, rfl⟩ := hPtrS
                obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                obtain ⟨hEqStep, hStepRes⟩ :=
                  WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                rw [hEqStep] at evMatch
                set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                cases bs with
                | nil =>
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                  rcases hStepRes with ⟨rfl, rfl, rfl⟩
                  cases hDL
                  cases evMatch with | matchValue evHVar hSelM evArmM =>
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evArmM
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings, ↓reduceIte, bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelM
                  rcases hSelM with ⟨rfl, rfl⟩
                  obtain ⟨hNilSafe, hNilTy⟩ := firstNilArm_safe_ty hNilF hArmsSafe hValidArms hTy hNil
                  have hszNil : sizeOf eNil < sz := by
                    have := sizeOf_firstNilArm_lt hNil; simp at hsz; omega
                  have hLMnil : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eNil = true :=
                    fun v hv => varOnlyLoadedIn_firstNilArm (hLMarms v hv) hNil
                  have hEnvNil := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 0) (vB := .field 0) (vR := .ptr (.enum Blake3Spec.byteStreamEnum) addr)
                  obtain ⟨vOrig, hOrig2, evNilO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                    ihSz (sizeOf eNil) hszNil eNil (Nat.le_refl _) stepped loadMap (c1 + 1) env tOut
                      _ localsOrig hOpt1a hOrig1a vOpt hOpt' hNilSafe hNilTy hLMnil hEnvNil evArmM
                  refine ⟨vOrig, hOrig2, ?_, extOpt1a.trans extOpt2, extOrig1a.trans extOrig2,
                    hRelRes, hTyRes⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstNilArm_selectArm hNoColD hNeCtor hValidArms hNil) evNilO
                | cons b rest =>
                  obtain ⟨rPtr, hTupEq, hBSRest⟩ := hStepRes
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                  rcases hTupEq with ⟨rfl, rfl, rfl⟩
                  cases hDL with | @cons _ _ tailAddr _ hgetTail hDLRest =>
                  cases evMatch with | matchValue evHVar hSelM evArmM =>
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evArmM
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings, zero_ne_one, ↓reduceIte, bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelM
                  rcases hSelM with ⟨rfl, rfl⟩
                  obtain ⟨hs0, hs1, hNe01, hConsSafe, hConsTy⟩ :=
                    firstConsArm_safe_ty hEnAnyD hConsF hArmsSafe hValidArms hTy hCons
                  obtain ⟨hNilSafe, _⟩ := firstNilArm_safe_ty hNilF hArmsSafe hValidArms hTy hNil
                  have hc3Le : c1 + 1 ≤ (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2 :=
                    (rewriteByteListExpr_plain d stepped loadMap (c1 + 1) eNil
                      (exprSafeForByteListElim_plain hNilSafe)).2
                  have hBFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                      (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsByteVar c1) =
                      some (zbsByteVar c1, .field (b.toNat : F)) := by
                    simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsByteVar c1 c1)]
                  have hRFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                      (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsRestVar c1) =
                      some (zbsRestVar c1, vR) := by
                    simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsRestVar c1 c1),
                      beq_eq_false_iff_ne.mpr (zbsByteVar_ne_zbsRestVar c1 c1)]
                  have evBody := wrapConsPat_backward hs0 hs1 (isZbsName_zbsRestVar c1)
                    hBFind hRFind evArmM
                  have hEnvBase := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 1) (vB := .field (b.toNat : F)) (vR := vR)
                  let stepped0 : List (String × String × String) := (match scrut with
                    | .var sVar => if (loadMap.lookup sVar).isNone then
                        (sVar, zbsByteVar c1, zbsRestVar c1) :: stepped else stepped
                    | _ => stepped)
                  let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                  let loadMap1 : List (String × String) := (match p1 with
                    | .bind q1 =>
                      if useLM
                      then (q1, zbsRestVar c1) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                    | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                  have hEnvStepped : StreamEnvRel d prog.enums (c1 + 1)
                      stepped0
                      loadMap env hOpt1a hOrig1a
                      ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt) localsOrig := by
                    dsimp only [stepped0]
                    cases scrut with
                    | var sVar =>
                      dsimp only
                      split
                      · simp only [exprSafeForByteListElim] at hScrutSafe
                        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrutO
                        obtain ⟨hfindOrigS, _⟩ := evalExpr_var_inv evScrutO
                        exact hEnvBase.add_stepped (Nat.lt_succ_self c1) (by simpa using hScrutSafe)
                          hBFind hRFind hBSRest hfindOrigS hgetTail hDLRest
                      · exact hEnvBase
                    | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                    | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                    | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                    | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                      exact hEnvBase
                  have hEnvCons := (hEnvStepped.weaken_c hc3Le).extend_cons
                    (k := c1) (b := b) (useLM := useLM)
                    (Nat.lt_of_lt_of_le (Nat.lt_succ_self c1) hc3Le) hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                  have hEnvCons' : StreamEnvRel d prog.enums
                      (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2
                      (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                      loadMap1
                      (consAbsEnvPrefix d p0 p1 ++ env)
                      (consOptHeap p1 useLM hOpt1a vR) hOrig1a
                      (consOptLocals p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt))
                      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                        localsOrig) := by
                    cases p1 with
                    | wildcard => exact hEnvCons
                    | bind q1 => exact hEnvCons
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  have hszCons : sizeOf eCons < sz := by
                    have := sizeOf_firstConsArm_lt hCons; simp at hsz; omega
                  have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                      varOnlyLoadedIn v eCons = true := by
                    intro v hv
                    have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                        varOnlyLoadedIn v eCons = true := by
                      intro hv0
                      rw [lookup_dropBoundLoadMap] at hv0
                      cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                      | true => rw [hct] at hv0; simp at hv0
                      | false =>
                        simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                        rcases varOnlyLoadedIn_firstConsArm (hLMarms v hv0) hCons with hmem | hok
                        · rw [hmem] at hct; cases hct
                        · exact hok
                    cases p1 with
                    | wildcard => exact hOldLM hv
                    | bind q1 =>
                      dsimp only [loadMap1, useLM] at hv
                      cases hvol : varOnlyLoadedIn q1 eCons with
                      | false =>
                        simp only [hvol] at hv
                        simp only [Bool.false_eq_true, ↓reduceIte] at hv
                        exact hOldLM hv
                      | true =>
                        simp only [hvol] at hv
                        simp only [↓reduceIte, List.lookup] at hv
                        cases hvq : (v == q1) with
                        | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                        | false => rw [hvq] at hv; exact hOldLM hv
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  have hExtStep : ∀ (u : Bool), Heap.Extends hOpt1a (consOptHeap p1 u hOpt1a vR) := by
                    intro u; cases p1 <;> cases u <;>
                      first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                  have evBody' : EvalExprN worldOpt depth []
                      (consOptLocals p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt))
                      (qualifyExprF F (rewriteByteListExpr d
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                        loadMap1
                        (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2 eCons).1)
                      (consOptHeap p1 useLM hOpt1a vR)
                      vOpt hOpt' := by
                    cases p1 with
                    | wildcard => cases scrut <;> exact evBody
                    | bind q1 => cases scrut <;> exact evBody
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                    ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ _ _ tOut _ _ _ hOrig1a vOpt hOpt'
                      hConsSafe hConsTy hLMcons hEnvCons' evBody'
                  refine ⟨vOrig, hOrig2, ?_, (extOpt1a.trans (hExtStep useLM)).trans extOpt2,
                    extOrig1a.trans extOrig2, hRelRes, hTyRes⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstConsArm_selectArm hNoColD hNeCtor hValidArms hCons) evConsO
              | none =>
                rw [rewriteByteListExpr_matchValue_some_none d stepped loadMap c hBLArms hNil hCons] at ev
                dsimp only at ev
                simp only [callE, Lower.seqE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                  Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_zero] at ev
                obtain ⟨vH, vB, vR, hOpt1, evStep, evSeq⟩ := evalExprN_let_tuple3_inv_z ev
                obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_z evStep
                obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS⟩ :=
                  ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                    localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe htScrut hLMscrut hEnv evScrut
                have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                  (rewriteByteListExpr_plain d stepped loadMap c scrut
                    (exprSafeForByteListElim_plain hScrutSafe)).2
                obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                  cases hBS0 <;> exact ⟨_, rfl⟩
                obtain ⟨addr, rfl⟩ := hPtrS
                obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                obtain ⟨hEqStep, hStepRes⟩ :=
                  WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                rw [hEqStep] at evSeq
                set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                obtain ⟨_, hOpt1b, evAssert, evNilBody⟩ := evalExprN_let_wildcard_inv evSeq
                obtain ⟨vEq, hOpt1c, evHVar, evZero, _⟩ := evalExprN_assertEq_inv_z evAssert
                obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                rw [hEqH] at evZero
                simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                  true_and] at hfindH; subst hfindH
                obtain ⟨hEq0, hEqZ⟩ := evalExprN_literal_inv evZero
                rw [hEqZ] at evNilBody
                cases bs with
                | cons b rest =>
                  obtain ⟨rPtr, hTupEq, _⟩ := hStepRes
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                  rcases hTupEq with ⟨rfl, rfl, rfl⟩
                  exact absurd (Value.field.inj hEq0) one_ne_zero
                | nil =>
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                  rcases hStepRes with ⟨rfl, rfl, rfl⟩
                  cases hDL
                  obtain ⟨hNilSafe, hNilTy⟩ := firstNilArm_safe_ty hNilF hArmsSafe hValidArms hTy hNil
                  have hszNil : sizeOf eNil < sz := by
                    have := sizeOf_firstNilArm_lt hNil; simp at hsz; omega
                  have hLMnil : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eNil = true :=
                    fun v hv => varOnlyLoadedIn_firstNilArm (hLMarms v hv) hNil
                  have hEnvNil := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 0) (vB := .field 0) (vR := .ptr (.enum Blake3Spec.byteStreamEnum) addr)
                  obtain ⟨vOrig, hOrig2, evNilO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                    ihSz (sizeOf eNil) hszNil eNil (Nat.le_refl _) stepped loadMap (c1 + 1) env tOut
                      _ localsOrig hOpt1a hOrig1a vOpt hOpt' hNilSafe hNilTy hLMnil hEnvNil evNilBody
                  refine ⟨vOrig, hOrig2, ?_, extOpt1a.trans extOpt2, extOrig1a.trans extOrig2,
                    hRelRes, hTyRes⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstNilArm_selectArm hNoColD hNeCtor hValidArms hNil) evNilO
            | none =>
              cases hCons : firstConsArm d arms with
              | none =>
                simp [hNil, hCons] at hHasArm
              | some pCons =>
                rcases pCons with ⟨p0, p1, eCons⟩
                rw [rewriteByteListExpr_matchValue_none_some d stepped loadMap c hBLArms hNil hCons] at ev
                obtain ⟨hs0, hs1, hNe01, hConsSafe, hConsTy⟩ :=
                  firstConsArm_safe_ty hEnAnyD hConsF hArmsSafe hValidArms hTy hCons
                have hszCons : sizeOf eCons < sz := by
                  have := sizeOf_firstConsArm_lt hCons; simp at hsz; omega
                cases hHit : lookupSteppedScrut stepped scrut with
                | some pair =>
                  rcases pair with ⟨bNm, rNm⟩
                  rw [hHit] at ev
                  cases scrut with
                  | var sVar =>
                    simp only [lookupSteppedScrut] at hHit
                    obtain ⟨_, k, hk, rfl, rfl⟩ := hEnv.stepped_fresh sVar bNm rNm (lookup_mem hHit)
                    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hBFind, hRFind, hBSRest,
                      hfindOrigS, hgetTail, hDLRest⟩ := hEnv.stepped_ok sVar _ _ hHit
                    have evBody := wrapConsPat_backward hs0 hs1 (isZbsName_zbsRestVar k)
                      hBFind hRFind ev
                    let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                    let loadMap1 : List (String × String) := (match p1 with
                      | .bind q1 =>
                        if useLM
                        then (q1, zbsRestVar k) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                        else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                    have hEnvCons := hEnv.extend_cons (k := k) (b := b) (useLM := useLM)
                      hk hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                    have hEnvCons' : StreamEnvRel d prog.enums c
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
                        loadMap1
                        (consAbsEnvPrefix d p0 p1 ++ env)
                        (consOptHeap p1 useLM hOpt rVal) hOrig
                        (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
                        (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                          localsOrig) := by
                      cases p1 with
                      | wildcard => exact hEnvCons
                      | bind q1 => exact hEnvCons
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                        varOnlyLoadedIn v eCons = true := by
                      intro v hv
                      have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                          varOnlyLoadedIn v eCons = true := by
                        intro hv0
                        rw [lookup_dropBoundLoadMap] at hv0
                        cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                        | true => rw [hct] at hv0; simp at hv0
                        | false =>
                          simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                          rcases varOnlyLoadedIn_firstConsArm (hLMarms v hv0) hCons with hmem | hok
                          · rw [hmem] at hct; cases hct
                          · exact hok
                      cases p1 with
                      | wildcard => exact hOldLM hv
                      | bind q1 =>
                        dsimp only [loadMap1, useLM] at hv
                        cases hvol : varOnlyLoadedIn q1 eCons with
                        | false =>
                          simp only [hvol] at hv
                          simp only [Bool.false_eq_true, ↓reduceIte] at hv
                          exact hOldLM hv
                        | true =>
                          simp only [hvol] at hv
                          simp only [↓reduceIte, List.lookup] at hv
                          cases hvq : (v == q1) with
                          | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                          | false => rw [hvq] at hv; exact hOldLM hv
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hExtStep : ∀ (u : Bool), Heap.Extends hOpt (consOptHeap p1 u hOpt rVal) := by
                      intro u; cases p1 <;> cases u <;>
                        first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                    have evBody' : EvalExprN worldOpt depth []
                        (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
                        (qualifyExprF F (rewriteByteListExpr d
                          (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
                          loadMap1 c eCons).1)
                        (consOptHeap p1 useLM hOpt rVal)
                        vOpt hOpt' := by
                      cases p1 with
                      | wildcard => exact evBody
                      | bind q1 => exact evBody
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                      ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ c _ tOut _ _ _ hOrig vOpt hOpt'
                        hConsSafe hConsTy hLMcons hEnvCons' evBody'
                    refine ⟨vOrig, hOrig2, ?_, (hExtStep useLM).trans extOpt2, extOrig2, hRelRes, hTyRes⟩
                    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                      Function.comp_def]
                    exact .matchValue (.var hfindOrigS)
                      (firstConsArm_selectArm hNoColD hNeCtor hValidArms hCons) evConsO
                  | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                  | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                  | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                  | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                    simp [lookupSteppedScrut] at hHit
                | none =>
                  rw [hHit] at ev
                  dsimp only at ev
                  simp only [callE, Lower.seqE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_one] at ev
                  obtain ⟨vH, vB, vR, hOpt1, evStep, evSeq⟩ := evalExprN_let_tuple3_inv_z ev
                  obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_z evStep
                  obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS⟩ :=
                    ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                      localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe htScrut hLMscrut hEnv evScrut
                  have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                    (rewriteByteListExpr_plain d stepped loadMap c scrut
                      (exprSafeForByteListElim_plain hScrutSafe)).2
                  obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                  have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                    cases hBS0 <;> exact ⟨_, rfl⟩
                  obtain ⟨addr, rfl⟩ := hPtrS
                  obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                  obtain ⟨hEqStep, hStepRes⟩ :=
                    WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                  rw [hEqStep] at evSeq
                  set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                  obtain ⟨_, hOpt1b, evAssert, evConsWrap⟩ := evalExprN_let_wildcard_inv evSeq
                  obtain ⟨vEq, hOpt1c, evHVar, evOne, _⟩ := evalExprN_assertEq_inv_z evAssert
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evOne
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  obtain ⟨hEq1, hEqZ⟩ := evalExprN_literal_inv evOne
                  rw [hEqZ] at evConsWrap
                  cases bs with
                  | nil =>
                    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                    rcases hStepRes with ⟨rfl, rfl, rfl⟩
                    exact absurd (Value.field.inj hEq1) zero_ne_one
                  | cons b rest =>
                    obtain ⟨rPtr, hTupEq, hBSRest⟩ := hStepRes
                    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                    rcases hTupEq with ⟨rfl, rfl, rfl⟩
                    cases hDL with | @cons _ _ tailAddr _ hgetTail hDLRest =>
                    have hBFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsByteVar c1) =
                        some (zbsByteVar c1, .field (b.toNat : F)) := by
                      simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsByteVar c1 c1)]
                    have hRFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsRestVar c1) =
                        some (zbsRestVar c1, vR) := by
                      simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsRestVar c1 c1),
                        beq_eq_false_iff_ne.mpr (zbsByteVar_ne_zbsRestVar c1 c1)]
                    have evBody := wrapConsPat_backward hs0 hs1 (isZbsName_zbsRestVar c1)
                      hBFind hRFind evConsWrap
                    have hEnvBase := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                      (vH := .field 1) (vB := .field (b.toNat : F)) (vR := vR)
                    let stepped0 : List (String × String × String) := (match scrut with
                      | .var sVar => if (loadMap.lookup sVar).isNone then
                          (sVar, zbsByteVar c1, zbsRestVar c1) :: stepped else stepped
                      | _ => stepped)
                    let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                    let loadMap1 : List (String × String) := (match p1 with
                      | .bind q1 =>
                        if useLM
                        then (q1, zbsRestVar c1) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                        else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                    have hEnvStepped : StreamEnvRel d prog.enums (c1 + 1)
                        stepped0
                        loadMap env hOpt1a hOrig1a
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt) localsOrig := by
                      dsimp only [stepped0]
                      cases scrut with
                      | var sVar =>
                        dsimp only
                        split
                        · simp only [exprSafeForByteListElim] at hScrutSafe
                          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrutO
                          obtain ⟨hfindOrigS, _⟩ := evalExpr_var_inv evScrutO
                          exact hEnvBase.add_stepped (Nat.lt_succ_self c1) (by simpa using hScrutSafe)
                            hBFind hRFind hBSRest hfindOrigS hgetTail hDLRest
                        · exact hEnvBase
                      | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                      | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                      | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                      | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                        exact hEnvBase
                    have hEnvCons := hEnvStepped.extend_cons
                      (k := c1) (b := b) (useLM := useLM)
                      (Nat.lt_succ_self c1) hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                    have hEnvCons' : StreamEnvRel d prog.enums (c1 + 1)
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                        loadMap1
                        (consAbsEnvPrefix d p0 p1 ++ env)
                        (consOptHeap p1 useLM hOpt1a vR) hOrig1a
                        (consOptLocals p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                          ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                            (zbsRestVar c1, vR) :: localsOpt))
                        (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                          localsOrig) := by
                      cases p1 with
                      | wildcard => exact hEnvCons
                      | bind q1 => exact hEnvCons
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                        varOnlyLoadedIn v eCons = true := by
                      intro v hv
                      have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                          varOnlyLoadedIn v eCons = true := by
                        intro hv0
                        rw [lookup_dropBoundLoadMap] at hv0
                        cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                        | true => rw [hct] at hv0; simp at hv0
                        | false =>
                          simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                          rcases varOnlyLoadedIn_firstConsArm (hLMarms v hv0) hCons with hmem | hok
                          · rw [hmem] at hct; cases hct
                          · exact hok
                      cases p1 with
                      | wildcard => exact hOldLM hv
                      | bind q1 =>
                        dsimp only [loadMap1, useLM] at hv
                        cases hvol : varOnlyLoadedIn q1 eCons with
                        | false =>
                          simp only [hvol] at hv
                          simp only [Bool.false_eq_true, ↓reduceIte] at hv
                          exact hOldLM hv
                        | true =>
                          simp only [hvol] at hv
                          simp only [↓reduceIte, List.lookup] at hv
                          cases hvq : (v == q1) with
                          | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                          | false => rw [hvq] at hv; exact hOldLM hv
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hExtStep : ∀ (u : Bool), Heap.Extends hOpt1a (consOptHeap p1 u hOpt1a vR) := by
                      intro u; cases p1 <;> cases u <;>
                        first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                    have evBody' : EvalExprN worldOpt depth []
                        (consOptLocals p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                          ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                            (zbsRestVar c1, vR) :: localsOpt))
                        (qualifyExprF F (rewriteByteListExpr d
                          (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                          loadMap1 (c1 + 1) eCons).1)
                        (consOptHeap p1 useLM hOpt1a vR)
                        vOpt hOpt' := by
                      cases p1 with
                      | wildcard => cases scrut <;> exact evBody
                      | bind q1 => cases scrut <;> exact evBody
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                      ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ _ _ tOut _ _ _ hOrig1a vOpt hOpt'
                        hConsSafe hConsTy hLMcons hEnvCons' evBody'
                    refine ⟨vOrig, hOrig2, ?_, (extOpt1a.trans (hExtStep useLM)).trans extOpt2,
                      extOrig1a.trans extOrig2, hRelRes, hTyRes⟩
                    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                      Function.comp_def]
                    exact .matchValue evScrutO
                      (firstConsArm_selectArm hNoColD hNeCtor hValidArms hCons) evConsO
          · have hBLFalse : armsMatchByteList d arms = false := by
              cases h : armsMatchByteList d arms <;> simp_all
            simp only [hBLFalse, Bool.false_eq_true, ↓reduceIte] at hArmsCond
            rw [rewriteByteListExpr_matchValue_false d stepped loadMap c hBLFalse] at ev
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
              Function.comp_def] at ev ⊢
            cases ev with | matchValue evScrut hSel evBranch =>
            rename_i vSOpt hOpt1 bindsOpt armBodyOpt
            obtain ⟨vSOrig, hOrig1, evScrutO, extOpt1, extOrig1, hRelS, hTyS⟩ :=
              ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env tScrut
                localsOpt localsOrig hOpt hOrig vSOpt hOpt1 hScrutSafe htScrut hLMscrut hEnv evScrut
            have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c scrut
                (exprSafeForByteListElim_plain hScrutSafe)).2
            have hSelSim : ∀ {as : List (Pat × Expr)} {c0 : Nat},
                sizeOf as < sz →
                as.all (fun a => patSafeForByteListElim d a.1) = true →
                armsSafeForByteListElim d as = true →
                inferArmsAbsTy? prog d env tScrut as = some tOut →
                (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v as = true) →
                SourceSemantics.selectArm worldOpt [] hOpt1 vSOpt
                  ((rewriteByteListArms d stepped loadMap c0 as).1.map fun a =>
                    (qualifyPatF F a.1, qualifyExprF F a.2)) =
                  .ok (some (bindsOpt, armBodyOpt)) →
                ∃ (p : Pat) (b : Expr) (cArm : Nat) (bindsOrig : Environment F Nat)
                  (bindsAbs : List (String × ByteListAbsTy)),
                  c0 ≤ cArm ∧ sizeOf b < sz ∧
                  armBodyOpt = qualifyExprF F (rewriteByteListExpr d
                    (dropBoundStepped p.bindingNames stepped)
                    (dropBoundLoadMap p.bindingNames loadMap) cArm b).1 ∧
                  exprSafeForByteListElim d b = true ∧
                  inferAbsTy? prog d (bindsAbs ++ env) b = some tOut ∧
                  (∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
                    varOnlyLoadedIn v b = true) ∧
                  SourceSemantics.selectArm worldOrig [] hOrig1 vSOrig
                    (as.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
                    .ok (some (bindsOrig, qualifyExprF F b)) ∧
                  List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt1 hOrig1 a.2 b.2)
                    bindsOpt bindsOrig ∧
                  List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d prog.enums hOpt1 a.2 b.2)
                    bindsOpt bindsAbs ∧
                  (∀ b ∈ bindsOpt, !isZbsName b.1 = true) ∧
                  bindsOpt.map Prod.fst = p.bindingNames := by
              intro as
              induction as with
              | nil =>
                intro c0 _ _ _ _ _ hs
                simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
              | cons arm rest ihA =>
                rcases arm with ⟨p, b⟩
                intro c0 hszA hPAll hASafe hATy hALM hs
                simp only [List.all_cons, Bool.and_eq_true] at hPAll
                simp only [armsSafeForByteListElim, Bool.and_eq_true] at hASafe
                unfold inferArmsAbsTy? at hATy
                cases hbind : bindPatAbsTy? prog.enums p tScrut env with
                | none => rw [hbind] at hATy; simp at hATy
                | some env' =>
                  rw [hbind] at hATy; dsimp only at hATy
                  cases htb : inferAbsTy? prog d env' b with
                  | none => rw [htb] at hATy; simp at hATy
                  | some t1 =>
                    rw [htb] at hATy; dsimp only at hATy
                    have hArmRes : t1 = tOut ∧
                        (rest ≠ [] → inferArmsAbsTy? prog d env tScrut rest = some tOut) := by
                      cases rest with
                      | nil => simp only [Option.some.injEq] at hATy; exact ⟨hATy, fun h => absurd rfl h⟩
                      | cons a1 as1 =>
                        cases ht2 : inferArmsAbsTy? prog d env tScrut (a1 :: as1) with
                        | none => rw [ht2] at hATy; simp at hATy
                        | some t2 =>
                          rw [ht2] at hATy; dsimp only at hATy
                          split at hATy
                          · next heq =>
                            simp only [Option.some.injEq] at hATy
                            have heq' : t1 = t2 := beq_iff_eq.mp heq
                            exact ⟨hATy, fun _ => by rw [← heq', hATy]⟩
                          · cases hATy
                    simp only [rewriteByteListArms, List.map_cons, SourceSemantics.selectArm,
                      bind, Except.bind, pure, Except.pure] at hs ⊢
                    cases hmOpt : worldOpt.matchPattern [] hOpt1 (qualifyPatF F p) vSOpt with
                    | error _ => rw [hmOpt] at hs; cases hs
                    | ok optB =>
                      rw [hmOpt] at hs
                      cases optB with
                      | some bOpt =>
                        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        obtain ⟨bOrig, hmOrig, hRelB, hZbsB, hNmsB⟩ :=
                          (StreamValRel.matchPattern_sim hPAll.1 hRelS).1 bOpt hmOpt
                        obtain ⟨bAbs, rfl, hTyB⟩ :=
                          ValHasAbsTy.matchPattern_bind hPAll.1 hTyS hbind hmOpt
                        rw [hmOrig]
                        have hszB : sizeOf b < sz := by simp at hszA; omega
                        have hLMB : ∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
                            varOnlyLoadedIn v b = true := by
                          intro v hv
                          rw [lookup_dropBoundLoadMap] at hv
                          cases hct : p.bindingNames.contains v with
                          | true => rw [hct] at hv; simp at hv
                          | false =>
                            simp only [hct, Bool.not_false, ↓reduceIte] at hv
                            have ha := hALM v hv
                            simp only [varOnlyLoadedInArms, hct, Bool.false_or, Bool.and_eq_true] at ha
                            exact ha.1
                        exact ⟨p, b, c0, bOrig, bAbs, Nat.le_refl _, hszB, rfl, hASafe.1,
                          by rw [htb, hArmRes.1], hLMB, rfl, hRelB, hTyB, hZbsB, hNmsB⟩
                      | none =>
                        simp only at hs
                        have hmOrig : worldOrig.matchPattern [] hOrig1 (qualifyPatF F p) vSOrig = Except.ok none :=
                          (StreamValRel.matchPattern_sim hPAll.1 hRelS).2 hmOpt
                        rw [hmOrig]; simp only
                        cases rest with
                        | nil =>
                          simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
                        | cons a1 as1 =>
                          have hszRest : sizeOf (a1 :: as1) < sz := by simp at hszA ⊢; omega
                          have hcBLe : c0 ≤ (rewriteByteListExpr d
                              (dropBoundStepped p.bindingNames stepped)
                              (dropBoundLoadMap p.bindingNames loadMap) c0 b).2 :=
                            (rewriteByteListExpr_plain d _ _ c0 b
                              (exprSafeForByteListElim_plain hASafe.1)).2
                          have hLMR : ∀ v, (loadMap.lookup v).isSome →
                              varOnlyLoadedInArms v (a1 :: as1) = true := by
                            intro v hv
                            have ha := hALM v hv
                            simp only [varOnlyLoadedInArms, Bool.and_eq_true] at ha
                            simpa only [varOnlyLoadedInArms, Bool.and_eq_true] using ha.2
                          obtain ⟨p', b', cArm, bOrig, bAbs, hcArmLe, hszB', hBodyEq, hBSafe',
                            hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
                            ihA hszRest hPAll.2 hASafe.2 (hArmRes.2 (by simp)) hLMR hs
                          exact ⟨p', b', cArm, bOrig, bAbs, Nat.le_trans hcBLe hcArmLe, hszB',
                            hBodyEq, hBSafe', hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩
            have hszArms : sizeOf arms < sz := by simp at hsz; omega
            obtain ⟨p, b, cArm, bindsOrig, bindsAbs, hcArmLe, hszB, rfl, hBSafe, hBTy, hLMB,
              hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
              hSelSim hszArms hArmsCond hArmsSafe hTy hLMarms hSel
            have hEnvArm := ((hEnv.mono extOpt1 extOrig1).weaken_c (Nat.le_trans hc1Le hcArmLe)).extend_pat
              hRelB hTyB hZbsB hNmsB
            obtain ⟨vOrig, hOrig2, evBranchO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
              ihSz (sizeOf b) hszB b (Nat.le_refl _)
                (dropBoundStepped p.bindingNames stepped)
                (dropBoundLoadMap p.bindingNames loadMap)
                cArm (bindsAbs ++ env) tOut
                (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
                hOpt1 hOrig1 vOpt hOpt' hBSafe hBTy hLMB hEnvArm evBranch
            exact ⟨vOrig, hOrig2, .matchValue evScrutO hSelO evBranchO,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes⟩
      | global _ _ | control _ _ | constructAs _ _ _ _ | record _ _
      | member _ _ | update _ _ | «repeat» _ _ | slice _ _ _ =>
        simp [exprSafeForByteListElim] at hSafe

/-- **Certified whole-program backward soundness of zero-copy `ByteList` → `Bytes::Stream`
elimination (`rewriteByteListProgram`)**: any `EvalFn` derivation of any function `f ∈ prog.functions`
in `worldOpt` (on `StreamValRel`-related and `ValHasAbsTy`-typed arguments) simulates back to
an `EvalFn` derivation of `f` in `worldOrig`, preserving `StreamValRel` and `ValHasAbsTy`. -/
theorem rewriteByteListProgram_backward {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridge prog d worldOpt worldOrig)
    {f : Fn} (hf : f ∈ prog.functions)
    {argsOpt argsOrig : List (SourceValue F)} {hOpt hOrig : Heap F}
    {rOpt : SourceValue F} {hOpt' : Heap F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy d prog.enums hOpt)
      (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt)
    (ev : EvalFn worldOpt (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn worldOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy d prog.enums hOpt' (absTyOfLower prog.enums f.result) rOpt := by
  have hElig := hBridge.elig
  simp only [canElimByteList, Bool.and_eq_true] at hElig
  have hfAll := List.all_eq_true.mp hElig.2 f hf
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfAll
  have hParamNd : (f.params.map Prod.fst).Nodup := namesNodup_iff_nodup.mp hfAll.1.1.1.1.2
  have hBodySafe : exprSafeForByteListElim d f.body = true := hfAll.1.2
  have hBodyTy : inferAbsTy? prog d
      (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
      some (absTyOfLower prog.enums f.result) := hfAll.2
  obtain ⟨depth, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d f).body) = true := by
    rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
    exact (rewriteByteListExpr_plain d [] [] 0 f.body
      (exprSafeForByteListElim_plain hBodySafe)).1
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt f hf) hPlainBody evN
  have hEnvInit := streamEnvRel_init_params hParamNd hRelArgs hTyArgs
  obtain ⟨rOrig, hOrig', evBodyO, extOpt, extOrig, hRelRes, hTyRes⟩ :=
    evalExprN_rewriteByteList_backward hBridge depth f.body [] [] 0
      (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty))
      (absTyOfLower prog.enums f.result)
      ((f.params.map Prod.fst).zip argsOpt)
      ((f.params.map Prod.fst).zip argsOrig)
      hOpt hOrig rOpt hOpt' hBodySafe hBodyTy
      (fun _ hv => by simp [List.lookup] at hv) hEnvInit evBody
  exact ⟨rOrig, hOrig', .intro (hBridge.progOrig f hf hRelArgs hTyArgs) evBodyO,
    extOpt, extOrig, hRelRes, hTyRes⟩

/-- **Certified public-entrypoint specialization of `rewriteByteListProgram_backward`**: for any
field-input, field-output entrypoint `f ∈ prog.functions` (such as `main0` / `IxVM::verify_claim`),
every `EvalFn` derivation on `worldOpt` produces the **exact same** pointer-free result `r`
in `worldOrig`. -/
theorem rewriteByteListProgram_backward_fields {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridge prog d worldOpt worldOrig)
    {f : Fn} (hf : f ∈ prog.functions)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    {hOpt hOrig : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn worldOpt (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig',
      EvalFn worldOrig (qualified f.name) (xs.map Value.field) hOrig r hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      r.pointerFree = true := by
  have hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) (xs.map Value.field) (xs.map Value.field) := by
    have go : ∀ ys : List F,
        List.Forall₂ (StreamValRel d hOpt hOrig) (ys.map Value.field) (ys.map Value.field) := by
      intro ys
      induction ys with
      | nil => exact .nil
      | cons y yt ih => exact .cons (.field y) ih
    exact go xs
  have hTyArgs : List.Forall₂ (ValHasAbsTy d prog.enums hOpt)
      (absTyOfLowerList prog.enums (f.params.map Prod.snd)) (xs.map Value.field) := by
    have go : ∀ {ps : List (String × Lower.Ty)} {ys : List F},
        ps.all (fun p => p.2 == .field) = true → ys.length = ps.length →
        List.Forall₂ (ValHasAbsTy d prog.enums hOpt)
          (absTyOfLowerList prog.enums (ps.map Prod.snd)) (ys.map Value.field) := by
      intro ps
      induction ps with
      | nil =>
        intro ys _ hl; cases ys <;> simp at hl; exact .nil
      | cons p rest ih =>
        intro ys hall hl
        cases ys with
        | nil => simp at hl
        | cons y yt =>
          simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
          simp only [List.length_cons, Nat.succ.injEq] at hl
          simp only [List.map_cons, absTyOfLowerList, hall.1, absTyOfLower]
          exact .cons (.pf (by simp [Value.pointerFree])) (ih hall.2 hl)
    exact go hFieldParams hlen
  obtain ⟨rOrig, hOrig', evO, extOpt, extOrig, hRelRes, hTyRes⟩ :=
    rewriteByteListProgram_backward hBridge hf hRelArgs hTyArgs ev
  rw [hFieldRes, absTyOfLower] at hTyRes
  obtain ⟨rfl, hpf⟩ := hRelRes.pointerFree_eq hTyRes.pf_inv
  exact ⟨hOrig', evO, extOpt, extOrig, hpf⟩

end ZeroCopyByteListBackward

/-! ### 7.4 Axiom Fences for Zero-Copy `ByteList` → `Bytes::Stream` -/

section ZeroCopyAxiomFences

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_blake3_hash_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_blake3_hash_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_authStream_zeroCopy_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_authStream_zeroCopy_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_ixvm_read_channel_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_ixvm_read_channel_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_ixvm_read_tag_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_ixvm_read_tag_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.rewriteByteListProgram_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteByteListProgram_backward

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.rewriteByteListProgram_backward_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteByteListProgram_backward_fields

end ZeroCopyAxiomFences


end IxCC.AiurBackend.CompressionIntrinsicsProof

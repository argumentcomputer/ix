import IxCCAiur.WitnessIOProofs
import IxCCAiur.RecursiveEntry
import IxCCAiur.KernelPrimCore
import IxCCAiur.WorldMask
import IxCCAiur.ParamsEntrySound

namespace IxCC.AiurBackend.RecursiveEntry

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open WitnessIO

private theorem evalReadCheckedChannel_inv {F : Type} [Field F] [DecidableEq F]
    {s : Generic.Source F} {d : Nat} {env : Environment F Nat}
    {var : String} {ch : Nat} {next : Generic.Expr F} {h h' : Heap F} {res : SourceValue F}
    (field : Gadgets.FieldCompatible F) (io : IxVMIOWorld s.world)
    (readers : checkStarkIOFunctions s = true)
    (hU32 : Gadgets.WorldHasFn s.world (Lower.qualified ParamsEntry.checkU32Name) ["x"]
      (Lower.qualifyExprF F ParamsEntry.checkU32Body))
    (ev : Backward.EvalExprN s.world d [] env
      (.letValue (.tuple [.bind (var ++ "_idx"), .bind (var ++ "_len")])
        (.hint (.tuple [.field, .field]) (.tuple [.literal (ch : F), .literal (0 : F)]) "stark.io.info")
        (.letValue (.bind (var ++ "_clen"))
          (.call (Lower.qualified ParamsEntry.checkU32Name) (some []) [.var (var ++ "_len")])
          (.letValue (.bind var)
            (.call "StarkIO::read_byte_stream" (some [])
              [.literal (ch : F), .var (var ++ "_idx"), .var (var ++ "_clen")])
            next))) h res h') :
    ∃ (bs : List UInt8) (v : SourceValue F) (idxVal lenVal clenVal : SourceValue F) (mid : Heap F),
      Heap.Extends h mid ∧ ByteStreamRel mid bs v ∧ bs.length < 2 ^ 32 ∧
      Backward.EvalExprN s.world d []
        ((var, v) :: (var ++ "_clen", clenVal) :: (var ++ "_idx", idxVal) ::
          (var ++ "_len", lenVal) :: env) next mid res h' := by
  obtain ⟨vIdx, vLen, h1, eh, ec⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv ev
  generalize ha : (Value.tuple [vIdx, vLen] : SourceValue F) = answer at eh
  cases eh with
  | hint ek _ =>
    obtain ⟨_, _, _, eCh, e0, _⟩ := KernelPrimSpec.evalExprN_tuple2_inv ek
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eCh
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
    obtain ⟨vClen, h2, eCheck, eReadLet⟩ := Backward.evalExprN_let_bind_inv ec
    obtain ⟨_, _, _, _, eLenVar, evU32⟩ := KernelPrimSpec.evalExprN_call1_inv eCheck
    obtain ⟨_, rfl⟩ := Backward.evalExprN_var_inv eLenVar
    obtain ⟨rfl, n, hn, _, rfl⟩ := ParamsEntry.checkU32_sound_N_core io hU32 evU32
    obtain ⟨vStream, h3, eReadCall, eNext⟩ := Backward.evalExprN_let_bind_inv eReadLet
    obtain ⟨_, _, _, _, _, _, _, _, eC, eI, eL, evRead⟩ := KernelPrimSpec.evalExprN_call3_inv eReadCall
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eC
    obtain ⟨_, rfl⟩ := Backward.evalExprN_var_inv eI
    obtain ⟨hClen, rfl⟩ := Backward.evalExprN_var_inv eL
    simp at hClen
    subst hClen
    obtain ⟨ext, bs, hrel, _, hlen⟩ := starkIo_read_byte_stream_len_sound field
      (starkIOWorld_of_check io.bytes readers) (lt_trans hn (by decide)) evRead.toEvalFn
    exact ⟨bs, vStream, vIdx, vLen, .field (n : F), h3, ext, hrel, hlen ▸ hn, eNext⟩

/-- A successful unit-returning recursive entry produced three valid byte streams of length
strictly below `2 ^ 32` on the same heap and the generated input adapter returned one on those streams. -/
theorem wrapper_accepts {F : Type} [Field F] [DecidableEq F]
    {s : Generic.Source F} {i : Nat} (field : Gadgets.FieldCompatible F)
    (io : IxVMIOWorld s.world)
    (readers : checkStarkIOFunctions s = true)
    (checkedWord : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (checked : World.checkFunction s (wrapper i) = true)
    (systemDigest claimsDigest : SourceValue F) {h h' : Heap F}
    (ev : EvalFn s.world (Lower.qualified (Lower.entryName i)) [systemDigest, claimsDigest]
      h (.tuple []) h') :
    ∃ (streams : List (List UInt8)) (pointers : List (SourceValue F)) (mid : Heap F),
      streams.length = 3 ∧ (∀ bs ∈ streams, bs.length < 2 ^ 32) ∧
      Heap.Extends h mid ∧
      List.Forall₂ (ByteStreamRel mid) streams pointers ∧
      EvalFn s.world (Lower.qualified "_recursive_inputs") ([systemDigest, claimsDigest] ++ pointers)
        mid (.field 1) h' := by
  have hwrap := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified (wrapper i).name) checked
  have hU32 := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified ParamsEntry.checkU32Fn.name) checkedWord
  obtain ⟨d, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  have hplain : Lower.isPlainExpr (Lower.qualifyExprF F (wrapper i).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]; rfl
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hwrap hplain evN
  change Backward.EvalExprN s.world d []
    (["system_digest", "claims_digest"].zip [systemDigest, claimsDigest])
    (Lower.qualifyExprF F
      (.letValue (.tuple [.bind "w0_idx", .bind "w0_len"])
        (.hint (.tuple [.field, .field]) (.tuple [Lower.litE 1, Lower.litE 0]) "stark.io.info")
        (Lower.letE "w0_clen" (Lower.callE ParamsEntry.checkU32Name [Lower.vE "w0_len"])
          (Lower.letE "w0" (Lower.callE "StarkIO::read_byte_stream"
            [Lower.litE 1, Lower.vE "w0_idx", Lower.vE "w0_clen"])
            (.letValue (.tuple [.bind "w1_idx", .bind "w1_len"])
              (.hint (.tuple [.field, .field]) (.tuple [Lower.litE 2, Lower.litE 0]) "stark.io.info")
              (Lower.letE "w1_clen" (Lower.callE ParamsEntry.checkU32Name [Lower.vE "w1_len"])
                (Lower.letE "w1" (Lower.callE "StarkIO::read_byte_stream"
                  [Lower.litE 2, Lower.vE "w1_idx", Lower.vE "w1_clen"])
                  (.letValue (.tuple [.bind "w2_idx", .bind "w2_len"])
                    (.hint (.tuple [.field, .field]) (.tuple [Lower.litE 0, Lower.litE 0]) "stark.io.info")
                    (Lower.letE "w2_clen" (Lower.callE ParamsEntry.checkU32Name [Lower.vE "w2_len"])
                      (Lower.letE "w2" (Lower.callE "StarkIO::read_byte_stream"
                        [Lower.litE 0, Lower.vE "w2_idx", Lower.vE "w2_clen"])
                        (Lower.letE "ok"
                          (Lower.callE (Lower.qualified "_recursive_inputs")
                            [Lower.vE "system_digest", Lower.vE "claims_digest",
                             Lower.vE "w0", Lower.vE "w1", Lower.vE "w2"])
                          (Lower.seqE
                            (.builtin (.assertEq (Lower.assertion "witness wrapper assertion failed"))
                              [Lower.vE "ok", Lower.litE 1])
                            (.tuple []))))))))))))) h (.tuple []) h' at body
  have hqU32 : Lower.qualifyName ParamsEntry.checkU32Name =
      Lower.qualified ParamsEntry.checkU32Name := by decide
  have hqRead : Lower.qualifyName "StarkIO::read_byte_stream" = "StarkIO::read_byte_stream" := by
    decide
  have hqInputs : Lower.qualifyName (Lower.qualified "_recursive_inputs") =
      Lower.qualified "_recursive_inputs" := by decide
  simp only [Lower.letE, Lower.seqE, Lower.callE,
    Lower.vE, Lower.litE, Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    Generic.Expr.map, Generic.Pattern.map, List.map, Option.map_some,
    hqU32, hqRead, hqInputs] at body
  obtain ⟨bs0, v0, _, _, _, h1, ext1, rel0, hlt0, body1⟩ :=
    evalReadCheckedChannel_inv (var := "w0") (ch := 1) field io readers hU32 (by simpa using body)
  obtain ⟨bs1, v1, _, _, _, h2, ext2, rel1, hlt1, body2⟩ :=
    evalReadCheckedChannel_inv (var := "w1") (ch := 2) field io readers hU32 (by simpa using body1)
  obtain ⟨bs2, v2, _, _, _, h3, ext3, rel2, hlt2, body3⟩ :=
    evalReadCheckedChannel_inv (var := "w2") (ch := 0) field io readers hU32 (by simpa using body2)
  obtain ⟨vOk, h4, eCallInputs, eAssertSeq⟩ := Backward.evalExprN_let_bind_inv body3
  obtain ⟨_, _, _, _, hargs, evInputs⟩ := Backward.evalExprN_call_inv eCallInputs
  cases hargs with | cons eS hargs =>
  cases hargs with | cons eC hargs =>
  cases hargs with | cons eW0 hargs =>
  cases hargs with | cons eW1 hargs =>
  cases hargs with | cons eW2 hargs =>
  cases hargs
  obtain ⟨hS, rfl⟩ := Backward.evalExprN_var_inv eS
  obtain ⟨hC, rfl⟩ := Backward.evalExprN_var_inv eC
  obtain ⟨hW0, rfl⟩ := Backward.evalExprN_var_inv eW0
  obtain ⟨hW1, rfl⟩ := Backward.evalExprN_var_inv eW1
  obtain ⟨hW2, rfl⟩ := Backward.evalExprN_var_inv eW2
  simp at hS hC hW0 hW1 hW2
  subst hS; subst hC; subst hW0; subst hW1; subst hW2
  obtain ⟨_, _, eAssert, eDone⟩ := Backward.evalExprN_let_wildcard_inv eAssertSeq
  obtain ⟨_, _, _, eOk, eLit1, hEq1, _⟩ := KernelPrimSpec.evalExprN_assertEq_inv eAssert
  obtain ⟨hOk, rfl⟩ := Backward.evalExprN_var_inv eOk
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eLit1
  simp at hOk
  subst hOk
  subst hEq1
  cases eDone with | tuple empty =>
  cases empty
  refine ⟨[bs0, bs1, bs2], [v0, v1, v2], _, rfl, ?_, (ext1.trans ext2).trans ext3, ?_, ?_⟩
  · intro bs hbs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
    rcases hbs with rfl | rfl | rfl <;> assumption
  · exact List.Forall₂.cons (rel0.mono (ext2.trans ext3))
      (List.Forall₂.cons (rel1.mono ext3) (List.Forall₂.cons rel2 List.Forall₂.nil))
  · simpa using evInputs.toEvalFn

/-- info: 'IxCC.AiurBackend.RecursiveEntry.wrapper_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrapper_accepts

open WitnessIO KernelPrimSpec Backward
open Lower (qualified qualifyExprF qualifyName isPlainExpr)
open Gadgets (WorldHasFn FieldCompatible)

variable {F : Type} [Field F] [DecidableEq F]

/-- Each head is a canonical natural-number limb list encoding precisely one byte.
Each tail pointer addresses the rest of the list in the same heap. -/
inductive LimbBytes (d : DataByteListDesc) (h : Heap F) : List UInt8 → SourceValue F → Prop where
  | nil : LimbBytes d h [] (.construct (qualified d.enumName) d.nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {word tail : SourceValue F} {addr : Nat}
      (head : RepLimbsC h b.toNat word) (cell : h[addr]? = some tail)
      (rest : LimbBytes d h bs tail) :
      LimbBytes d h (b :: bs) (.construct (qualified d.enumName) d.consCtor
        [word, .ptr (.enum (qualified d.enumName)) addr])

omit [DecidableEq F] in
theorem LimbBytes.mono {d : DataByteListDesc} {h h' : Heap F} (ext : Heap.Extends h h')
    {bs : List UInt8} {v : SourceValue F} (rep : LimbBytes d h bs v) : LimbBytes d h' bs v := by
  induction rep with
  | nil => exact .nil
  | cons head cell _ ih => exact .cons (repLimbsC_mono ext head) (ext.getElem?_eq cell) ih

theorem byteConverter_limbs {world : World F} (d : Layout) (wide : d.byteIsLimbs = true)
    (enumName : Lower.hasDoubleColon d.bytes.enumName.toList = false)
    (helper : Lower.hasDoubleColon (streamToDataByteListName d.bytes).toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    (hfn : WorldHasFn world (qualified (streamToDataByteListName d.bytes)) ["s"]
      (qualifyExprF F (byteConverter d).body))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F} (source : ByteStreamRel h bs v)
    (ev : EvalFn world (qualified (streamToDataByteListName d.bytes)) [v] h r h') :
    Heap.Extends h h' ∧ LimbBytes d.bytes h' bs r := by
  induction bs generalizing h h' v r with
  | nil | cons b bs ih =>
    obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
    have plain : isPlainExpr (qualifyExprF F (byteConverter d).body) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      simp only [byteConverter, wide]
      rfl
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn plain evN
    have eqName : qualifyName d.bytes.enumName = qualified d.bytes.enumName := by
      simp [qualifyName, enumName]
    have eqRec : qualifyName (streamToDataByteListName d.bytes) =
        qualified (streamToDataByteListName d.bytes) := by simp [qualifyName, helper]
    simp only [byteConverter, wide, Bool.not_true, Bool.false_eq_true, ite_false,
      streamToDataByteListFn, Lower.matchE, Lower.callE, Lower.vE, qualifyExprF,
      Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map,
      List.map, Option.map_some, Nat.cast_zero, eqName, eqRec] at body
    have br := WitnessIO.evalExprN_step_branch_inv io rfl source body
    have inst : instanceName [] (qualified d.bytes.enumName) (some []) = qualified d.bytes.enumName := by
      simp [instanceName, Instance.symbol]
    first
    | cases br with
      | construct en =>
        cases en
        rw [inst]
        exact ⟨Heap.Extends.refl _, .nil⟩
    | obtain ⟨p, tailRep, runCons⟩ := br
      cases runCons with
      | construct parts =>
        cases parts with | cons makeWord rest =>
        cases rest with | cons storeTail done =>
        cases done
        obtain ⟨_, _, _, _, varByte, cvt⟩ := KernelPrimSpec.evalExprN_call1_inv makeWord
        obtain ⟨foundByte, rfl⟩ := evalExprN_var_inv varByte
        simp at foundByte
        subst foundByte
        have hb : b.toNat < Lower.natLimit := lt_trans b.toNat_lt (by decide)
        obtain ⟨extWord, word⟩ := ops.klimbs_of_field_nat field hb cvt.toEvalFn
        obtain ⟨tail, ht, runTail, rfl, rfl⟩ := evalExprN_store_inv storeTail
        obtain ⟨_, _, _, _, varRest, recur⟩ := KernelPrimSpec.evalExprN_call1_inv runTail
        obtain ⟨foundRest, rfl⟩ := evalExprN_var_inv varRest
        simp at foundRest
        subst foundRest
        obtain ⟨extTail, related⟩ := ih (tailRep.mono extWord) recur.toEvalFn
        have ty : tail.type = .enum (qualified d.bytes.enumName) := by cases related <;> simp
        rw [inst, ty]
        exact ⟨(extWord.trans extTail).trans (Heap.Extends.snoc _ _),
          .cons (repLimbsC_mono (extTail.trans (Heap.Extends.snoc _ _)) word) (by simp)
            (related.mono (Heap.Extends.snoc _ _))⟩

/-- The converted stream represents the input bytes in the storage chosen by the typed program. -/
def InputBytes (d : Layout) (h : Heap F) (bs : List UInt8) (v : SourceValue F) : Prop :=
  if d.byteIsLimbs then LimbBytes d.bytes h bs v else
    DataByteListRel (qualified d.bytes.enumName) d.bytes.nilCtor d.bytes.consCtor h bs v

theorem byteConverter_sound {world : World F} (d : Layout)
    (enumName : Lower.hasDoubleColon d.bytes.enumName.toList = false)
    (helper : Lower.hasDoubleColon (streamToDataByteListName d.bytes).toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    (hfn : WorldHasFn world (qualified (streamToDataByteListName d.bytes)) ["s"]
      (qualifyExprF F (byteConverter d).body))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F} (source : ByteStreamRel h bs v)
    (ev : EvalFn world (qualified (streamToDataByteListName d.bytes)) [v] h r h') :
    Heap.Extends h h' ∧ InputBytes d h' bs r := by
  cases hv : d.byteIsLimbs with
  | false =>
    have hf : byteConverter d = streamToDataByteListFn d.bytes := by simp [byteConverter, hv]
    rw [hf] at hfn
    simpa only [InputBytes, hv, Bool.false_eq_true, ite_false] using
      streamToDataByteList_sound io enumName helper hfn source ev
  | true =>
    simpa only [InputBytes, hv, ite_true] using
      byteConverter_limbs d hv enumName helper field ops io hfn source ev

/-- info: 'IxCC.AiurBackend.RecursiveEntry.byteConverter_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms byteConverter_sound

/-- The circuit checks the original public field against its four-byte representation
before converting it to the quantity stored in the lowered record. -/
theorem checkedWord_sound {world : World F} (ty : Lower.Ty) (input : Lower.Expr)
    (field : FieldCompatible F) (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    (checked : WorldHasFn world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF F ParamsEntry.checkU32Body))
    {depth : Nat} {env : Environment F Nat} {h h' : Heap F} {v : SourceValue F}
    (ev : EvalExprN world depth [] env (qualifyExprF F (checkedWord ty input)) h v h') :
    ∃ (n : Nat) (mid : Heap F), n < 2 ^ 32 ∧
      EvalExprN world depth [] env (qualifyExprF F input) h (.field (n : F)) mid ∧
      Heap.Extends mid h' ∧
      if ty == BigNatLower.limbsTy then RepLimbsC h' n v else v = .field (n : F) := by
  have check_eq : Lower.qualifyName ParamsEntry.checkU32Name =
      qualified ParamsEntry.checkU32Name := by decide
  have splitCheck {height : Nat} {a b : Heap F} {r : SourceValue F}
      (run : EvalExprN world height [] env
        (qualifyExprF F (Lower.callE ParamsEntry.checkU32Name [input])) a r b) :
      ∃ n : Nat, n < 2 ^ 32 ∧ r = .field (n : F) ∧
        EvalExprN world height [] env (qualifyExprF F input) a (.field (n : F)) b := by
    simp only [Lower.callE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, List.map,
      check_eq] at run
    obtain ⟨_, _, _, _, arg, call⟩ := KernelPrimSpec.evalExprN_call1_inv run
    obtain ⟨rfl, n, hn, rfl, hr⟩ := ParamsEntry.checkU32_sound_N_core io checked call
    exact ⟨n, hn, hr, arg⟩
  by_cases limbs : (ty == BigNatLower.limbsTy) = true
  · simp only [checkedWord, limbs, ite_true, Lower.callE, qualifyExprF, Lower.qualifyExpr,
      Generic.Expr.map, List.map] at ev
    obtain ⟨_, w, mid, _, arg, convert⟩ := KernelPrimSpec.evalExprN_call1_inv ev
    have ranged : EvalExprN world depth [] env
        (qualifyExprF F (Lower.callE ParamsEntry.checkU32Name [input])) h w mid := by
      simpa only [Lower.callE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, List.map] using arg
    obtain ⟨n, hn, rfl, original⟩ := splitCheck ranged
    have small : n < Lower.natLimit := lt_trans hn (by decide)
    obtain ⟨ext, rep⟩ := ops.klimbs_of_field_nat field small convert.toEvalFn
    exact ⟨n, mid, hn, original, ext, by simpa only [limbs, ite_true] using rep⟩
  · simp only [checkedWord, limbs] at ev
    obtain ⟨n, hn, hr, original⟩ := splitCheck ev
    exact ⟨n, h', hn, original, Heap.Extends.refl _, by simpa [limbs] using hr⟩

/-- info: 'IxCC.AiurBackend.RecursiveEntry.checkedWord_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedWord_sound

end IxCC.AiurBackend.RecursiveEntry

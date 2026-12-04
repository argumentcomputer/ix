import IxCCAiur.RecursiveEntry
import IxCCAiur.KernelPrimSpec
import IxCCAiur.InlineFuseDriverBridge

namespace IxCC.AiurBackend.RecursiveEntry

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open WitnessIO

/-- A successful unit-returning recursive entry produced three valid byte streams on the
same heap and the generated input adapter returned one on those streams. -/
theorem wrapper_accepts {F : Type} [Field F] [DecidableEq F]
    {s : Generic.Source F} {i : Nat} (byteOps : WitnessByteContracts s.world)
    (readers : checkStarkIOFunctions s = true)
    (checked : World.checkFunction s (wrapper i) = true)
    (systemDigest claimsDigest : SourceValue F) {h h' : Heap F}
    (ev : EvalFn s.world (Lower.qualified (Lower.entryName i)) [systemDigest, claimsDigest]
      h (.tuple []) h') :
    ∃ (streams : List (List UInt8)) (pointers : List (SourceValue F)) (mid : Heap F),
      streams.length = 3 ∧ Heap.Extends h mid ∧
      List.Forall₂ (ByteStreamRel mid) streams pointers ∧
      EvalFn s.world (Lower.qualified "_recursive_inputs") ([systemDigest, claimsDigest] ++ pointers)
        mid (.field 1) h' := by
  have hwrap := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified (wrapper i).name) checked
  have hread : ∀ ch ∈ channels, ReaderWorld s.world ch.1 := by
    intro ch hc
    simp only [channels, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact starkIOWorld_of_check byteOps readers
  obtain ⟨streams, pointers, mid, hlen, ext, hrel, _, hin⟩ :=
    witness_wrapper_eval_inner_of_readers
      (checkFnName := Lower.qualified "_recursive_inputs")
      (pubParams := ["system_digest", "claims_digest"]) (assertOk := true)
      hread (by decide) (by
        change (["system_digest", "claims_digest", witnessVarName 0,
          witnessVarName 1, witnessVarName 2] : List String).Nodup
        have digit (n : Nat) (hn : n < 10) : Lower.natDigits n = [Nat.digitChar n] := by
          rw [Lower.natDigits]
          simp [hn]
        simp only [witnessVarName, digit 0 (by decide), digit 1 (by decide), digit 2 (by decide)]
        decide) hwrap ev
  exact ⟨streams, pointers, mid, hlen, ext, hrel, hin⟩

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

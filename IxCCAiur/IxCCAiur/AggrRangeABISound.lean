import IxCCAiur.WitnessIOProofs
import IxCCAiur.AggrRangeABI
import IxCCAiur.KernelPrimCore
import IxCCAiur.WorldMask
import IxCCAiur.ParamsEntrySound

namespace IxCC.AiurBackend.AggrRangeABI

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Gadgets (FieldCompatible evalFn_plain_inv)
open Backward (EvalFnN evalFnN_plain_inv evalExprN_let_bind_inv evalExprN_var_inv)
open KernelPrimSpec (evalExprN_let_tuple2_inv evalExprN_call1_inv evalExprN_call3_inv
  evalExprN_tuple2_inv)
open WitnessIO

/-- For any requested channel and key, even adversarial metadata yields only a
finite stream of checked bytes of length strictly below `2 ^ 32` on a successful call. -/
theorem readSlot_sound {F : Type} [Field F] [DecidableEq F]
    {s : Generic.Source F} (field : FieldCompatible F) (io : IxVMIOWorld s.world)
    (checkedIO : checkStarkIOFunctions s = true)
    (checkedWord : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (checkedSlot : World.checkFunction s readSlot = true)
    (ch key : SourceValue F) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world (Lower.qualified readSlot.name) [ch, key] h r h') :
    Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r ∧
      isValidByteList (bs.map UInt8.toNat) ∧ bs.length < 2 ^ 32 := by
  have hf := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified readSlot.name) checkedSlot
  have hU32 := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified ParamsEntry.checkU32Fn.name) checkedWord
  have hp : Lower.isPlainExpr (Lower.qualifyExprF F readSlot.body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    rfl
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := evalFnN_plain_inv hf hp evN
  have hqU32 : Lower.qualifyName ParamsEntry.checkU32Name =
      Lower.qualified ParamsEntry.checkU32Name := by decide
  have hqRead : Lower.qualifyName "StarkIO::read_byte_stream" = "StarkIO::read_byte_stream" := by
    decide
  simp only [readSlot, AggrStreamABI.readSlot, Lower.qualifyExprF, Lower.qualifyExpr,
    Lower.qualifyPat, Lower.qualifyTy, Lower.letE, Lower.callE, Lower.vE,
    Generic.Expr.map, Generic.Pattern.map, List.map, Option.map_some, hqU32, hqRead] at body
  obtain ⟨off, len, hm, eh, ec⟩ := evalExprN_let_tuple2_inv body
  generalize ha : (Value.tuple [off, len] : SourceValue F) = answer at eh
  cases eh with
  | hint ek _ =>
    obtain ⟨_, _, _, ech, ekey, _⟩ := evalExprN_tuple2_inv ek
    obtain ⟨_, rfl⟩ := evalExprN_var_inv ech
    obtain ⟨_, rfl⟩ := evalExprN_var_inv ekey
    obtain ⟨clen, h1, eCheck, eReadCall⟩ := evalExprN_let_bind_inv ec
    obtain ⟨_, _, _, _, eLenVar, evU32⟩ := evalExprN_call1_inv eCheck
    obtain ⟨_, rfl⟩ := evalExprN_var_inv eLenVar
    obtain ⟨rfl, n, hn, _, rfl⟩ := ParamsEntry.checkU32_sound_N_core io hU32 evU32
    obtain ⟨_, _, _, _, _, _, _, _, e0, e1, e2, evRead⟩ := evalExprN_call3_inv eReadCall
    obtain ⟨_, rfl⟩ := evalExprN_var_inv e0
    obtain ⟨_, rfl⟩ := evalExprN_var_inv e1
    obtain ⟨hClenVar, rfl⟩ := evalExprN_var_inv e2
    simp at hClenVar
    subst hClenVar
    obtain ⟨ext, bs, hrel, hval, hlen⟩ := starkIo_read_byte_stream_len_sound field
      (starkIOWorld_of_check io.bytes checkedIO) (lt_trans hn (by decide)) evRead.toEvalFn
    exact ⟨ext, bs, hrel, hval, hlen ▸ hn⟩

/-- info: 'IxCC.AiurBackend.AggrRangeABI.readSlot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readSlot_sound

end IxCC.AiurBackend.AggrRangeABI

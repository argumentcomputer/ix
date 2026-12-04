import IxCCAiur.AggrRangeABI
import IxCCAiur.InlineFuseDriverBridge

namespace IxCC.AiurBackend.AggrRangeABI

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Gadgets (evalFn_plain_inv evalExpr_var_inv evalExpr_tuple2_inv)
open TypedGadgets (evalExpr_call3_inv)
open WitnessIO

/-- For any requested channel and key, even adversarial metadata yields only a
finite stream of checked bytes on a successful call. -/
theorem readSlot_sound {F : Type} [Field F] [DecidableEq F]
    {s : Generic.Source F} (byteOps : WitnessByteContracts s.world)
    (checkedIO : checkStarkIOFunctions s = true)
    (checkedSlot : World.checkFunction s readSlot = true)
    (ch key : SourceValue F) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world (Lower.qualified readSlot.name) [ch, key] h r h') :
    Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hf := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified readSlot.name) checkedSlot
  have hp : Lower.isPlainExpr (Lower.qualifyExprF F readSlot.body) = true := by
    rw [Lower.qualifyExprF, Lower.isPlainExpr_map]
    simp [readSlot, AggrStreamABI.readSlot, Lower.qualifyExpr, Lower.isPlainExpr, Lower.isPlainList, Lower.callE, Lower.vE]
  obtain ⟨_, body⟩ := evalFn_plain_inv hf hp ev
  simp only [readSlot, AggrStreamABI.readSlot, Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    Lower.callE, Lower.vE, Generic.Expr.map, Generic.Pattern.map, List.map] at body
  obtain ⟨off, len, hm, eh, ec⟩ := Gadgets.evalExpr_let_tuple2_inv body
  generalize ha : (Value.tuple [off, len] : SourceValue F) = answer at eh
  cases eh with
  | hint ek _ =>
    obtain ⟨_, _, _, ech, ekey, _⟩ := evalExpr_tuple2_inv ek
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ech
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ekey
    obtain ⟨_, _, _, _, _, _, e0, e1, e2, eRead⟩ := evalExpr_call3_inv ec
    obtain ⟨_, rfl⟩ := evalExpr_var_inv e0
    obtain ⟨_, rfl⟩ := evalExpr_var_inv e1
    obtain ⟨_, rfl⟩ := evalExpr_var_inv e2
    exact starkIo_read_byte_stream_sound (starkIOWorld_of_check byteOps checkedIO) eRead

/-- info: 'IxCC.AiurBackend.AggrRangeABI.readSlot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readSlot_sound

end IxCC.AiurBackend.AggrRangeABI

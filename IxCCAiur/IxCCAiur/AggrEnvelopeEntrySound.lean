import IxCCAiur.AggrBoxedBytes
import IxCCAiur.AggrRangeABISound
import IxCCAiur.RecursiveEntrySound
import IxCCAiur.CompressionIntrinsics

/-! # Aggregation-envelope ingress for a typed byte list with an object spine -/

namespace IxCC.AiurBackend.AggrStreamABI

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open WitnessIO KernelPrimSpec Backward
open Lower (qualified qualifyExprF)
open Gadgets (WorldHasFn FieldCompatible)

variable {F : Type} [Field F] [DecidableEq F]

private theorem read_envelope_and_assert {s : Generic.Source F} {i : Nat}
    (field : FieldCompatible F) (io : IxVMIOWorld s.world) (stark : checkStarkIOFunctions s = true)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (slot : World.checkFunction s readSlot = true)
    (checked : World.checkFunction s (wrapper .envelope i) = true)
    {ds dc : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world (qualified (Lower.entryName i)) [ds, dc] h (.tuple []) h') :
    ∃ (bs : List UInt8) (v : SourceValue F) (readHeap : Heap F),
      EvalFn s.world (qualified readSlot.name) [.field 0, .field 0] h v readHeap ∧
      Heap.Extends h readHeap ∧ ByteStreamRel readHeap bs v ∧
      EvalFn s.world (qualified Entry.envelope.bridgeName) [ds, dc, v] readHeap (.field 1) h' := by
  have hwrap := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified (wrapper .envelope i).name) checked
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF F (wrapper .envelope i).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    rfl
  obtain ⟨_, body⟩ := evalFnN_plain_inv hwrap plain evN
  change EvalExprN _ _ _ (["allowed_digest", "out_claim_digest"].zip [ds, dc])
    (qualifyExprF F (Lower.letE "envelope"
      (Lower.callE (qualified readSlot.name) [Lower.litE 0, Lower.litE 0])
      (Lower.letE "accepted" (Lower.callE (qualified Entry.envelope.bridgeName)
        [Lower.vE "allowed_digest", Lower.vE "out_claim_digest", Lower.vE "envelope"])
        (Lower.seqE (.builtin (.assertEq (Lower.assertion "aggregation step rejected"))
          [Lower.vE "accepted", Lower.litE 1]) (.tuple []))))) h (.tuple []) h' at body
  have readName : Lower.qualifyName (qualified readSlot.name) = qualified readSlot.name := by decide
  have bridgeName : Lower.qualifyName (qualified Entry.envelope.bridgeName) =
      qualified Entry.envelope.bridgeName := by decide
  simp only [qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.letE, Lower.seqE, Lower.callE,
    Lower.vE, Lower.litE, Generic.Expr.map, Generic.Pattern.map, List.map, Option.map_some,
    Nat.cast_zero, Nat.cast_one, readName, bridgeName] at body
  obtain ⟨v, readHeap, read, inner⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, _, _, readChannel, readKey, callRead⟩ := evalExprN_call2_inv read
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv readChannel
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv readKey
  obtain ⟨ext, bs, bytes, _, _⟩ :=
    AggrRangeABI.readSlot_sound field io stark word slot _ _ callRead.toEvalFn
  obtain ⟨accepted, finish, run, tail⟩ := evalExprN_let_bind_inv inner
  obtain ⟨_, _, _, _, _, _, _, _, e0, e1, e2, call⟩ := evalExprN_call3_inv run
  obtain ⟨l0, rfl⟩ := evalExprN_var_inv e0
  obtain ⟨l1, rfl⟩ := evalExprN_var_inv e1
  obtain ⟨l2, rfl⟩ := evalExprN_var_inv e2
  simp at l0 l1 l2
  subst l0
  subst l1
  subst l2
  obtain ⟨_, _, assertion, done⟩ := evalExprN_let_wildcard_inv tail
  obtain ⟨_, _, _, test, one, equal, _⟩ := evalExprN_assertEq_inv assertion
  obtain ⟨value, rfl⟩ := evalExprN_var_inv test
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv one
  simp at value
  subst value
  subst equal
  cases done with | tuple empty =>
  cases empty
  exact ⟨bs, v, _, callRead.toEvalFn, ext, bytes, call.toEvalFn⟩

private theorem plainCheckedDigest (d : RecursiveEntry.Layout) (name : String) :
    Lower.isPlainExpr (RecursiveEntry.checkedDigest d name) = true := by
  unfold RecursiveEntry.checkedDigest
  rw [List.mapIdx_eq_zipIdx_map]
  change Lower.isPlainList _ = true
  generalize d.wordTypes.zipIdx = fields
  induction fields with
  | nil => rfl
  | cons field fields ih =>
    rcases field with ⟨ty, n⟩
    simp only [List.map_cons, Lower.isPlainList, ih, Bool.and_true]
    unfold RecursiveEntry.recordWord RecursiveEntry.checkedWord
    by_cases box : (ty == Lower.objTy) = true <;>
      by_cases limb : (ty == BigNatLower.limbsTy) = true <;> simp [box, limb] <;> rfl

private theorem envelope_bridge_sound {s : Generic.Source F} (d : Layout) (id : Fir.FunId)
    (tailBoxed : d.boxedTail = true)
    (digestLocal : Lower.hasDoubleColon d.core.digest.enumName.toList = false)
    (enumLocal : Lower.hasDoubleColon d.core.bytes.enumName.toList = false)
    (spineLocal : Lower.hasDoubleColon (streamToObjSpineName d.core.bytes).toList = false)
    (outerLocal : Lower.hasDoubleColon (streamToTailObjByteListName d.core.bytes d.boxedBytes).toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (spine : World.checkFunction s (streamToObjSpineFn d.core.bytes) = true)
    (outer : World.checkFunction s (byteConverter d) = true)
    (checked : World.checkFunction s (bridge .envelope d id) = true)
    {bs : List UInt8} {ds dc v r : SourceValue F} {h h' : Heap F} (input : ByteStreamRel h bs v)
    (ev : EvalFn s.world (qualified Entry.envelope.bridgeName) [ds, dc, v] h r h') :
    ∃ sd cd blob mid, Heap.Extends h mid ∧ RecursiveEntry.InputDigest d.core mid ds sd ∧
      RecursiveEntry.InputDigest d.core mid dc cd ∧ TailObjBytes d.core.bytes d.boxedBytes mid bs blob ∧
      EvalFn s.world (qualified (Lower.funName id)) [sd, cd, blob] mid r h' := by
  have check (f : Lower.Fn) (ok : World.checkFunction s f = true) :
      WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body) :=
    World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name) ok
  have conversion : byteConverter d = streamToTailObjByteListFn d.core.bytes d.boxedBytes := by
    simp [byteConverter, tailBoxed]
  have outerBody := check (byteConverter d) outer
  rw [conversion] at outerBody
  have spineBody := check _ spine
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  let arguments : List Lower.Expr := [RecursiveEntry.checkedDigest d.core "allowed_digest",
      RecursiveEntry.checkedDigest d.core "out_claim_digest",
      Lower.callE (byteConverter d).name [Lower.vE "envelope"]]
  have bodyEq : (bridge .envelope d id).body = Lower.callE (Lower.funName id) arguments := rfl
  have plain : Lower.isPlainExpr (qualifyExprF F (bridge .envelope d id).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF, bodyEq]
    simp [arguments, Lower.callE, Lower.vE, Lower.isPlainExpr, Lower.isPlainList, plainCheckedDigest]
  obtain ⟨_, run⟩ := evalFnN_plain_inv (check _ checked) plain evN
  rw [bodyEq] at run
  have qc : qualifyExprF F (Lower.callE (Lower.funName id) arguments) =
      .call (qualified (Lower.funName id)) (some []) (arguments.map (qualifyExprF F)) := by
    simp [Lower.callE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
      Lower.qualifyName_funName, List.map_map, Function.comp_def]
  rw [qc] at run
  simp only [arguments, List.map_cons, List.map_nil] at run
  obtain ⟨_, _, _, _, _, _, _, _, e0, e1, e2, call⟩ := evalExprN_call3_inv run
  have wordBody : WorldHasFn s.world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF F ParamsEntry.checkU32Body) := by
    have hw := check ParamsEntry.checkU32Fn word
    simpa only [ParamsEntry.checkU32Fn, List.map_cons, List.map_nil] using hw
  obtain ⟨xs, ext0, eqa, repa⟩ := RecursiveEntry.checkedDigest_sound d.core digestLocal field ops io
    wordBody (name := "allowed_digest") (pub := ds) (by rfl) e0
  obtain ⟨ys, ext1, eqc, repc⟩ := RecursiveEntry.checkedDigest_sound d.core digestLocal field ops io
    wordBody (name := "out_claim_digest") (pub := dc) (by rfl) e1
  have nameEq : Lower.qualifyName (streamToTailObjByteListName d.core.bytes d.boxedBytes) =
      qualified (streamToTailObjByteListName d.core.bytes d.boxedBytes) := by
    simp [Lower.qualifyName, outerLocal]
  rw [conversion] at e2
  simp only [Lower.callE, Lower.vE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, List.map,
    streamToTailObjByteListFn, nameEq] at e2
  obtain ⟨_, _, _, _, varEnvelope, callOuter⟩ := evalExprN_call1_inv e2
  obtain ⟨found, rfl⟩ := evalExprN_var_inv varEnvelope
  change some ("envelope", v) = some ("envelope", _) at found
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at found
  subst found
  obtain ⟨ext2, blobRep⟩ := streamToTailObjByteList_sound io d.core.bytes d.boxedBytes enumLocal
    spineLocal spineBody outerBody (input.mono (ext0.trans ext1)) callOuter.toEvalFn
  have hd : RecursiveEntry.InputDigest d.core _ ds _ := ⟨xs, eqa, repa⟩
  have hc : RecursiveEntry.InputDigest d.core _ dc _ := ⟨ys, eqc, repc⟩
  exact ⟨_, _, _, _, (ext0.trans ext1).trans ext2, hd.mono (ext1.trans ext2), hc.mono ext2,
    blobRep, call.toEvalFn⟩

private theorem inspectFields_eight {p : Aiur.Generic.Program Nat} {root n : Nat}
    {d : RecursiveEntry.Layout} {h t : Lower.Ty}
    (ok : RecursiveEntry.inspectFields p root n = .ok (d, h, t)) : d.wordTypes.length = 8 := by
  unfold RecursiveEntry.inspectFields at ok
  repeat' (split at ok <;> try contradiction)
  cases ok
  simp only [Bool.and_eq_true, beq_iff_eq] at *
  exact (‹(_ ∧ _ = 8) ∧ _›).1.2

/-- Successful layout inspection requires the public record to have eight fields. -/
theorem layoutFor_eight {p : Aiur.Generic.Program Nat} {root n : Nat} {d : Layout}
    (ok : layoutFor p root n = .ok d) : d.core.wordTypes.length = 8 := by
  unfold layoutFor at ok
  cases fields : RecursiveEntry.inspectFields p root n with
  | error e => simp [fields, bind, Except.bind] at ok
  | ok triple =>
    rcases triple with ⟨base, head, tail⟩
    have hw := inspectFields_eight fields
    simp only [fields, bind, Except.bind] at ok
    repeat' (split at ok <;> try contradiction)
    all_goals cases ok; exact hw

private theorem localName_of_noColon (name : String) (localName : ':' ∉ name.toList) :
    Lower.hasDoubleColon name.toList = false :=
  Lower.hasDoubleColon_false_of_no_colon fun _ hc eq => localName (eq ▸ hc)

private theorem spineNames_local (d : DataByteListDesc) (boxed : Bool)
    (localName : ':' ∉ d.enumName.toList) :
    Lower.hasDoubleColon (streamToObjSpineName d).toList = false ∧
      Lower.hasDoubleColon (streamToTailObjByteListName d boxed).toList = false := by
  constructor
  · apply localName_of_noColon
    simp [streamToObjSpineName, String.toList_append, localName]
  · apply localName_of_noColon
    cases boxed <;>
      simp [streamToTailObjByteListName, String.toList_append, localName]

/-- The production layout has a typed outer constructor and an object-list tail.
The reader and generated functions are checked against the prepared source. -/
structure CheckedEnvelopeIngress (program : Generic.Program Nat) (s : Generic.Source F)
    (d : Layout) (root : Fir.FunId) (i : Nat) : Prop where
  layout : layoutFor program root Entry.envelope.slots.length = .ok d
  boxedTail : d.boxedTail = true
  digestName : ':' ∉ d.core.digest.enumName.toList
  listName : ':' ∉ d.core.bytes.enumName.toList
  reader : checkStarkIOFunctions s = true
  generated : (functions .envelope d root i).all (World.checkFunction s) = true

/-- A generated data enum has a local numerical name, so both helper names are
resolved in the generated program module. -/
private theorem digits_noColon (n : Nat) : ':' ∉ Lower.natDigits n := by
  have digit : ∀ i : Fin 10, ':' ≠ Nat.digitChar i.val := by decide
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Lower.natDigits]
    split
    · next small =>
        simp only [List.mem_singleton]
        exact digit ⟨n, small⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨ih (n / 10) (by omega), digit ⟨n % 10, by omega⟩⟩

private theorem dataName_local (n : Nat) : ':' ∉ (TypedRep.dataName n).toList := by
  intro member
  rw [TypedRep.dataName, String.toList_ofList] at member
  rcases List.mem_cons.mp member with eq | tail
  · exact absurd eq (by decide)
  · exact digits_noColon n tail

/-- Construct the ingress hypotheses from the inspector, generated data names,
and the two prepared-World checks used by the aggregation driver. -/
theorem checkedEnvelopeIngress_of_dataNames {program : Generic.Program Nat} {s : Generic.Source F}
    {d : Layout} {root i digestId bytesId : Nat}
    (layout : layoutFor program root Entry.envelope.slots.length = .ok d)
    (boxed : d.boxedTail = true) (digest : d.core.digest.enumName = TypedRep.dataName digestId)
    (bytes : d.core.bytes.enumName = TypedRep.dataName bytesId)
    (checked : ((functions .envelope d root i).all (World.checkFunction s) &&
      checkStarkIOFunctions s) = true) : CheckedEnvelopeIngress program s d root i := by
  obtain ⟨helpers, reader⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨layout, boxed, digest ▸ dataName_local digestId,
    bytes ▸ dataName_local bytesId, reader, helpers⟩

/-- Both public digests and the byte stream from channel zero, key zero, occur
in the representation given to the selected verifier. The verifier returned one. -/
def EnvelopeAcceptedCall (world : World F) (d : Layout) (root : Fir.FunId)
    (allowedDigest outClaimDigest : SourceValue F) (h h' : Heap F) : Prop :=
  d.core.wordTypes.length = 8 ∧ ∃ (bs : List UInt8) (raw allowed claim blob : SourceValue F) (readHeap mid : Heap F),
    EvalFn world (qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
    Heap.Extends h readHeap ∧ ByteStreamRel readHeap bs raw ∧ Heap.Extends readHeap mid ∧
    RecursiveEntry.InputDigest d.core mid allowedDigest allowed ∧
    RecursiveEntry.InputDigest d.core mid outClaimDigest claim ∧
    TailObjBytes d.core.bytes d.boxedBytes mid bs blob ∧
    EvalFn world (qualified (Lower.funName root)) [allowed, claim, blob] mid (.field 1) h'

/-- Backward soundness for the checked unit-returning envelope wrapper. -/
theorem envelope_entry_calls_selected {program : Generic.Program Nat} {s : Generic.Source F}
    {d : Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedEnvelopeIngress program s d root i) (field : FieldCompatible F)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world (qualified (Lower.entryName i)) [allowed, claim] h (.tuple []) h') :
    EnvelopeAcceptedCall s.world d root allowed claim h h' := by
  have all := List.all_eq_true.mp checks.generated
  have contain (f : Lower.Fn) (member : f ∈
      [streamToObjSpineFn d.core.bytes, ParamsEntry.checkU32Fn, byteConverter d, readSlot,
       bridge .envelope d root, wrapper .envelope i]) : World.checkFunction s f = true :=
    all f (by simpa [functions, checks.boxedTail] using member)
  obtain ⟨bs, v, readHeap, read, ext, bytes, call⟩ :=
    read_envelope_and_assert field io checks.reader (contain _ (by simp))
      (contain _ (by simp)) (contain _ (by simp)) ev
  obtain ⟨spineLocal, outerLocal⟩ := spineNames_local d.core.bytes d.boxedBytes checks.listName
  obtain ⟨sd, cd, blob, mid, ext', hsd, hcd, hblob, selected⟩ := envelope_bridge_sound d root
    checks.boxedTail (localName_of_noColon _ checks.digestName) (localName_of_noColon _ checks.listName)
    spineLocal outerLocal field ops io (contain _ (by simp)) (contain _ (by simp))
    (contain _ (by simp)) (contain _ (by simp)) bytes call
  exact ⟨layoutFor_eight checks.layout, bs, v, sd, cd, blob, readHeap, mid, read, ext, bytes,
    ext', hsd, hcd, hblob, selected⟩

/-- An accepted call at the public `MultiStark::ix_aggr` alias reaches the
selected verifier on the two public digests and the faithfully converted envelope. -/
theorem envelope_alias_calls_selected {program : Generic.Program Nat} {s : Generic.Source F}
    {d : Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedEnvelopeIngress program s d root i) (field : FieldCompatible F)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = Entry.envelope.publicName)
    (target : spec.targetEntry = qualified (Lower.entryName i)) (pass : spec.assertOk = false)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    EnvelopeAcceptedCall s.world d root allowed claim h h' := by
  rw [← publicName] at ev
  have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped aliasChecked ev
  simp only [pass, Bool.false_eq_true, ite_false, target] at inner
  exact envelope_entry_calls_selected checks field ops io inner

/-- info: 'IxCC.AiurBackend.AggrStreamABI.envelope_entry_calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms envelope_entry_calls_selected

/-- info: 'IxCC.AiurBackend.AggrStreamABI.envelope_alias_calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms envelope_alias_calls_selected

end IxCC.AiurBackend.AggrStreamABI

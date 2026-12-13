import IxCCAiur.AggrEnvelopeFirPublic
import IxCCAiur.RecursiveEntryOrd

/-! # Address ordering of the aggregation envelope's root arguments

The envelope's byte list is a typed outer constructor over an object spine whose byte cells
and successors are each stored after they are built. Every pointer of the converted list
therefore addresses a lower cell (`streamToTailObjByteList_ord`), and the accepted envelope
call satisfies `RootValOk.RootArgsOk` (`publicEntryOk_goldilocks_ord`). -/

namespace IxCC.AiurBackend.AggrStreamABI

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open WitnessIO KernelPrimSpec Backward
open Lower (qualified qualifyExprF qualifyName)
open Gadgets (WorldHasFn FieldCompatible)
open HeapOrdered (HeapOrdered)

variable {F : Type} [Field F] [DecidableEq F]

/-! ## The object spine -/

/-- Address skeleton of an object spine: both pointers of a cons cell address lower cells and
the successor cell is itself ordered. -/
inductive ObjSpineOrd (h : Heap F) : Nat → SourceValue F → Prop where
  | nil {b : Nat} {en c : String} : ObjSpineOrd h b (.construct en c [])
  | cons {b : Nat} {en c : String} {t1 t2 : Aiur.Ty} {ba ta : Nat} {w : SourceValue F}
      (lb : ba < b) (lt : ta < b) (cell : h[ta]? = some w) (rest : ObjSpineOrd h ta w) :
      ObjSpineOrd h b (.construct en c [.ptr t1 ba, .ptr t2 ta])

omit [Field F] [DecidableEq F] in
theorem ObjSpineOrd.mono {h h' : Heap F} (hpre : h <+: h') {b : Nat} {v : SourceValue F}
    (hv : ObjSpineOrd h b v) : ObjSpineOrd h' b v := by
  induction hv with
  | nil => exact .nil
  | cons lb lt cell _ ih =>
    refine .cons lb lt ?_ ih
    obtain ⟨t, rfl⟩ := hpre
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp cell).1]
    exact cell

omit [DecidableEq F] in
/-- An object spine with an address skeleton is address-ordered. -/
theorem heapOrdered_of_objSpine {d : DataByteListDesc} {h : Heap F} {bs : List UInt8}
    {v : SourceValue F} (rep : ObjSpineBytes d h bs v) :
    ∀ {b : Nat}, ObjSpineOrd h b v → HeapOrdered h b v := by
  induction rep with
  | nil =>
    intro b _
    unfold HeapOrdered
    intro x hx
    simp at hx
  | cons byteCell tailCell _ ih =>
    intro b hs
    cases hs with
    | cons lb lt cell rest =>
      rw [tailCell] at cell
      cases cell
      unfold HeapOrdered
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · unfold HeapOrdered
        refine ⟨lb, _, byteCell, ?_⟩
        unfold HeapOrdered
        intro y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact HeapOrdered.field _ _
      · unfold HeapOrdered
        exact ⟨lt, _, tailCell, ih rest⟩

theorem streamToObjSpine_ord {world : World F} (io : IxVMIOWorld world) (d : DataByteListDesc)
    (noColon : Lower.hasDoubleColon (streamToObjSpineName d).toList = false)
    (checked : WorldHasFn world (qualified (streamToObjSpineName d)) ["s"]
      (qualifyExprF F (streamToObjSpineBody d)))
    {bs : List UInt8} {v result : SourceValue F} {h h' : Heap F} (input : ByteStreamRel h bs v)
    (ev : EvalFn world (qualified (streamToObjSpineName d)) [v] h result h') :
    ObjSpineOrd h' h'.length result := by
  induction bs generalizing h h' v result with
  | nil | cons b bs ih =>
    obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
    have plain : Lower.isPlainExpr (qualifyExprF F (streamToObjSpineBody d)) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      exact isPlainExpr_streamToObjSpineBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv checked plain evN
    have nameEq : qualifyName (streamToObjSpineName d) = qualified (streamToObjSpineName d) := by
      simp [qualifyName, noColon]
    have objEq : qualifyName Lower.objName = Lower.objQName := by decide
    simp only [streamToObjSpineBody, Lower.mk, Lower.natE, Lower.callE, Lower.vE, Lower.matchE,
      qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map,
      List.map, Option.map_some, Nat.cast_zero, nameEq, objEq] at body
    have br := evalExprN_step_branch_inv io rfl input body
    first
    | obtain ⟨_, args, rfl⟩ := evalExprN_construct_inv br
      cases args
      exact .nil
    | obtain ⟨tailPtr, tailInput, con⟩ := br
      obtain ⟨_, args, rfl⟩ := evalExprN_construct_inv con
      cases args with | cons putByte others =>
      cases others with | cons putRest done =>
      cases done
      obtain ⟨word, hm1, wordRun, rfl, rfl⟩ := evalExprN_store_inv putByte
      obtain ⟨rest, lastHeap, recurse, rfl, rfl⟩ := evalExprN_store_inv putRest
      have x1 := wordRun.heap_extends
      have x2 := recurse.heap_extends
      obtain ⟨_, _, _, _, varTail, runTail⟩ := KernelPrimSpec.evalExprN_call1_inv recurse
      obtain ⟨foundTail, rfl⟩ := evalExprN_var_inv varTail
      simp at foundTail
      subst foundTail
      have tail := ih (tailInput.mono (x1.trans (Heap.Extends.snoc _ _))) runTail.toEvalFn
      have hlen := x2.length_le
      simp only [List.length_append, List.length_singleton] at hlen
      refine .cons ?_ ?_ (by simp) (tail.mono (List.prefix_append _ _))
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_singleton]; omega

private theorem firstByte_eval {world : World F} (boxed : Bool) (b : UInt8)
    {depth : Nat} {env : Environment F Nat} {h h' : Heap F} {v : SourceValue F}
    (find : env.find? (·.1 == "b") = some ("b", .field (b.toNat : F)))
    (ev : EvalExprN world depth [] env (qualifyExprF F
      (if boxed then Lower.natE (Lower.vE "b") else Lower.vE "b")) h v h') :
    h' = h ∧ v = firstByte boxed b := by
  cases boxed with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Lower.vE, qualifyExprF, Lower.qualifyExpr,
      Generic.Expr.map] at ev
    obtain ⟨found, rfl⟩ := evalExprN_var_inv ev
    rw [find] at found
    exact ⟨rfl, by simpa [firstByte] using found.symm⟩
  | true =>
    have objEq : qualifyName Lower.objName = Lower.objQName := by decide
    simp only [ite_true, Lower.natE, Lower.mk, Lower.vE, qualifyExprF,
      Lower.qualifyExpr, Generic.Expr.map, List.map, Option.map_some, objEq] at ev
    cases ev with | construct args =>
    cases args with | cons var empty =>
    cases empty
    obtain ⟨found, rfl⟩ := evalExprN_var_inv var
    rw [find] at found
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at found
    subst found
    exact ⟨rfl, by simp [firstByte, instanceName, Instance.symbol]⟩

/-- `streamToTailObjByteList_sound`, with the converted list address-ordered. -/
theorem streamToTailObjByteList_ord {world : World F} (io : IxVMIOWorld world)
    (d : DataByteListDesc) (boxed : Bool)
    (enumLocal : Lower.hasDoubleColon d.enumName.toList = false)
    (spineLocal : Lower.hasDoubleColon (streamToObjSpineName d).toList = false)
    (spineChecked : WorldHasFn world (qualified (streamToObjSpineName d)) ["s"]
      (qualifyExprF F (streamToObjSpineBody d)))
    (outerChecked : WorldHasFn world (qualified (streamToTailObjByteListName d boxed)) ["s"]
      (qualifyExprF F (streamToTailObjByteListBody d boxed)))
    {bs : List UInt8} {src result : SourceValue F} {h h' : Heap F} (input : ByteStreamRel h bs src)
    (ev : EvalFn world (qualified (streamToTailObjByteListName d boxed)) [src] h result h') :
    Heap.Extends h h' ∧ TailObjBytes d boxed h' bs result ∧ HeapOrdered h' h'.length result := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF F (streamToTailObjByteListBody d boxed)) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    exact isPlainExpr_streamToTailObjByteListBody d boxed
  obtain ⟨_, body⟩ := evalFnN_plain_inv outerChecked plain evN
  have enumEq : qualifyName d.enumName = qualified d.enumName := by simp [qualifyName, enumLocal]
  have spineEq : qualifyName (streamToObjSpineName d) = qualified (streamToObjSpineName d) := by
    simp [qualifyName, spineLocal]
  have inst : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
    simp [instanceName, Instance.symbol]
  simp only [streamToTailObjByteListBody, Lower.callE, Lower.vE, Lower.matchE, qualifyExprF,
    Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map, List.map,
    Option.map_some, Nat.cast_zero, enumEq, spineEq] at body
  have br := evalExprN_step_branch_inv io rfl input body
  cases bs with
  | nil =>
    cases br with | construct args =>
    cases args
    rw [inst]
    refine ⟨Heap.Extends.refl _, .nil, ?_⟩
    unfold HeapOrdered
    intro x hx
    simp at hx
  | cons b bs =>
    obtain ⟨tailPtr, tailInput, con⟩ := br
    cases con with | construct args =>
    cases args with | cons head rest =>
    cases rest with | cons tail empty =>
    cases empty
    obtain ⟨rfl, rfl⟩ := firstByte_eval boxed b (by simp) head
    obtain ⟨_, _, _, _, varTail, recurse⟩ := KernelPrimSpec.evalExprN_call1_inv tail
    obtain ⟨found, rfl⟩ := evalExprN_var_inv varTail
    simp at found
    subst found
    obtain ⟨ext, rel⟩ :=
      streamToObjSpine_sound io d spineLocal spineChecked tailInput recurse.toEvalFn
    have ord := streamToObjSpine_ord io d spineLocal spineChecked tailInput recurse.toEvalFn
    rw [inst]
    refine ⟨ext, .cons rel, ?_⟩
    unfold HeapOrdered
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases boxed with
      | false => exact HeapOrdered.field _ _
      | true =>
        unfold HeapOrdered
        intro y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact HeapOrdered.field _ _
    · exact heapOrdered_of_objSpine rel ord

/-! ## The envelope bridge and wrapper, with ordering -/

private theorem readEnvelopeAssert {s : Generic.Source F} {i : Nat}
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

private theorem plainCheckedDigestOrd (d : RecursiveEntry.Layout) (name : String) :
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

private theorem envelope_bridge_ord {s : Generic.Source F} (d : Layout) (id : Fir.FunId)
    (tailBoxed : d.boxedTail = true)
    (digestLocal : Lower.hasDoubleColon d.core.digest.enumName.toList = false)
    (enumLocal : Lower.hasDoubleColon d.core.bytes.enumName.toList = false)
    (spineLocal : Lower.hasDoubleColon (streamToObjSpineName d.core.bytes).toList = false)
    (outerLocal : Lower.hasDoubleColon
      (streamToTailObjByteListName d.core.bytes d.boxedBytes).toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (spine : World.checkFunction s (streamToObjSpineFn d.core.bytes) = true)
    (outer : World.checkFunction s (byteConverter d) = true)
    (checked : World.checkFunction s (bridge .envelope d id) = true)
    {bs : List UInt8} {ds dc v r : SourceValue F} {h h' : Heap F} (input : ByteStreamRel h bs v)
    (ev : EvalFn s.world (qualified Entry.envelope.bridgeName) [ds, dc, v] h r h') :
    ∃ sd cd blob mid, Heap.Extends h mid ∧ RecursiveEntry.InputDigest d.core mid ds sd ∧
      RecursiveEntry.InputDigest d.core mid dc cd ∧
      TailObjBytes d.core.bytes d.boxedBytes mid bs blob ∧ HeapOrdered mid mid.length blob ∧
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
    simp [arguments, Lower.callE, Lower.vE, Lower.isPlainExpr, Lower.isPlainList,
      plainCheckedDigestOrd]
  obtain ⟨_, run⟩ := evalFnN_plain_inv (check _ checked) plain evN
  rw [bodyEq] at run
  have qc : qualifyExprF F (Lower.callE (Lower.funName id) arguments) =
      .call (qualified (Lower.funName id)) (some []) (arguments.map (qualifyExprF F)) := by
    simp [Lower.callE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
      Lower.qualifyName_funName, List.map_map, Function.comp_def]
  rw [qc] at run
  simp only [arguments, List.map_cons, List.map_nil] at run
  obtain ⟨_, _, _, _, _, _, _, _, e0, e1, e2, call⟩ := evalExprN_call3_inv run
  obtain ⟨xs, ext0, eqa, repa⟩ := RecursiveEntry.checkedDigest_sound d.core digestLocal field ops io
    (check _ word) (name := "allowed_digest") (pub := ds) (by rfl) e0
  obtain ⟨ys, ext1, eqc, repc⟩ := RecursiveEntry.checkedDigest_sound d.core digestLocal field ops io
    (check _ word) (name := "out_claim_digest") (pub := dc) (by rfl) e1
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
  obtain ⟨ext2, blobRep, blobOrd⟩ := streamToTailObjByteList_ord io d.core.bytes d.boxedBytes
    enumLocal spineLocal spineBody outerBody (input.mono (ext0.trans ext1)) callOuter.toEvalFn
  have hd : RecursiveEntry.InputDigest d.core _ ds _ := ⟨xs, eqa, repa⟩
  have hc : RecursiveEntry.InputDigest d.core _ dc _ := ⟨ys, eqc, repc⟩
  exact ⟨_, _, _, _, (ext0.trans ext1).trans ext2, hd.mono (ext1.trans ext2), hc.mono ext2,
    blobRep, blobOrd, call.toEvalFn⟩

private theorem localName_of_noColon' (name : String) (localName : ':' ∉ name.toList) :
    Lower.hasDoubleColon name.toList = false :=
  Lower.hasDoubleColon_false_of_no_colon fun _ hc eq => localName (eq ▸ hc)

private theorem spineNames_local' (d : DataByteListDesc) (boxed : Bool)
    (localName : ':' ∉ d.enumName.toList) :
    Lower.hasDoubleColon (streamToObjSpineName d).toList = false ∧
      Lower.hasDoubleColon (streamToTailObjByteListName d boxed).toList = false := by
  constructor
  · apply localName_of_noColon'
    simp [streamToObjSpineName, String.toList_append, localName]
  · apply localName_of_noColon'
    cases boxed <;>
      simp [streamToTailObjByteListName, String.toList_append, localName]

/-- `EnvelopeAcceptedCall`, with the converted byte list address-ordered at the call. -/
def EnvelopeAcceptedCallOrd (world : World F) (d : Layout) (root : Fir.FunId)
    (allowedDigest outClaimDigest : SourceValue F) (h h' : Heap F) : Prop :=
  d.core.wordTypes.length = 8 ∧ ∃ (bs : List UInt8) (raw allowed claim blob : SourceValue F)
    (readHeap mid : Heap F),
    EvalFn world (qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
    Heap.Extends h readHeap ∧ ByteStreamRel readHeap bs raw ∧ Heap.Extends readHeap mid ∧
    RecursiveEntry.InputDigest d.core mid allowedDigest allowed ∧
    RecursiveEntry.InputDigest d.core mid outClaimDigest claim ∧
    TailObjBytes d.core.bytes d.boxedBytes mid bs blob ∧ HeapOrdered mid mid.length blob ∧
    EvalFn world (qualified (Lower.funName root)) [allowed, claim, blob] mid (.field 1) h'

theorem envelope_alias_calls_selected_ord {program : Generic.Program Nat} {s : Generic.Source F}
    {d : Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedEnvelopeIngress program s d root i) (field : FieldCompatible F)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = Entry.envelope.publicName)
    (target : spec.targetEntry = qualified (Lower.entryName i)) (pass : spec.assertOk = false)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    EnvelopeAcceptedCallOrd s.world d root allowed claim h h' := by
  rw [← publicName] at ev
  have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped aliasChecked ev
  simp only [pass, Bool.false_eq_true, ite_false, target] at inner
  have all := List.all_eq_true.mp checks.generated
  have contain (f : Lower.Fn) (member : f ∈
      [streamToObjSpineFn d.core.bytes, ParamsEntry.checkU32Fn, byteConverter d, readSlot,
       bridge .envelope d root, wrapper .envelope i]) : World.checkFunction s f = true :=
    all f (by simpa [functions, checks.boxedTail] using member)
  obtain ⟨bs, v, readHeap, read, ext, bytes, call⟩ :=
    readEnvelopeAssert field io checks.reader (contain _ (by simp))
      (contain _ (by simp)) (contain _ (by simp)) inner
  obtain ⟨spineLocal, outerLocal⟩ := spineNames_local' d.core.bytes d.boxedBytes checks.listName
  obtain ⟨sd, cd, blob, mid, ext', hsd, hcd, hblob, oblob, selected⟩ := envelope_bridge_ord d root
    checks.boxedTail (localName_of_noColon' _ checks.digestName)
    (localName_of_noColon' _ checks.listName)
    spineLocal outerLocal field ops io (contain _ (by simp)) (contain _ (by simp))
    (contain _ (by simp)) (contain _ (by simp)) bytes call
  exact ⟨layoutFor_eight checks.layout, bs, v, sd, cd, blob, readHeap, mid, read, ext, bytes,
    ext', hsd, hcd, hblob, oblob, selected⟩

theorem layoutFor_core {program : Generic.Program Nat} {root : Fir.FunId} {n : Nat} {d : Layout}
    (ok : layoutFor program root n = .ok d) :
    ∃ head tail, RecursiveEntry.inspectFields program root n = .ok (d.core, head, tail) := by
  unfold layoutFor at ok
  cases fields : RecursiveEntry.inspectFields program root n with
  | error e => simp [fields, bind, Except.bind] at ok
  | ok triple =>
    rcases triple with ⟨base, head, tail⟩
    simp only [fields, bind, Except.bind] at ok
    repeat' (split at ok <;> try contradiction)
    all_goals (cases ok; exact ⟨head, tail, rfl⟩)

end IxCC.AiurBackend.AggrStreamABI

namespace IxCC.AiurBackend.AggrEnvelopeFirPublic

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open BigNatLower (BigNatPlan)
open BigNatWholeProof (BTVRs bigFast paramBigReps retBigRep)
open Fir (Program)
open Fir.Shape (ShapeCert ValsOk)
open RecursiveFirInput (CtorSlot BytesLayout PublicWords)
open AggrStreamABI (Entry layoutFor readSlot envelopeFirInputsOk encodeEnvelopeArgs
  CheckedEnvelopeIngress)
open HeapOrdered (HeapOrdered)
open RootValOk (RootArgsOk ordParamsOk)
open InlineFuseProof (ValOk)

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- The root arguments of an accepted envelope call satisfy `RootArgsOk`. -/
theorem envelopeRootArgsOk {program : Generic.Program Nat} {root : Fir.FunId}
    {d : AggrStreamABI.Layout}
    (lay : layoutFor program root Entry.envelope.slots.length = .ok d) {mid : Heap F}
    {ds dc sd cd blob : SourceValue F}
    (hsd : RecursiveEntry.InputDigest d.core mid ds sd)
    (hcd : RecursiveEntry.InputDigest d.core mid dc cd)
    (oblob : HeapOrdered mid mid.length blob) :
    RootArgsOk program root mid [sd, cd, blob] := by
  obtain ⟨head, tail, fields⟩ := AggrStreamABI.layoutFor_core lay
  have spec := RecursiveEntry.inspectFields_spec fields
  obtain ⟨f', hf', htys⟩ := spec.target
  intro f hf guard
  rw [hf'] at hf
  cases hf
  have one : Entry.envelope.slots.length = 1 := rfl
  rw [htys, one] at guard ⊢
  unfold ordParamsOk at guard
  simp only [Bool.and_eq_true] at guard
  obtain ⟨hS, hl⟩ := guard
  generalize RootValOk.reachEnums _ _ = S at hS hl
  simp only [List.replicate, RootValOk.ordTyOkList, Bool.and_eq_true] at hl
  obtain ⟨hD, -, hL, -⟩ := hl
  exact .cons (RecursiveEntry.valOk_inputDigest hS hD spec.digest hsd)
    (.cons (RecursiveEntry.valOk_inputDigest hS hD spec.digest hcd)
      (.cons (RootValOk.valOk_of_heapOrdered hS _ _ _ hL oblob) .nil))

/-- `publicEntryOk_sound`, with `RootArgsOk` for the arguments of the root call. -/
theorem publicEntryOk_sound_ord {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {i : Nat}
    {program : Generic.Program Nat} {s : Generic.Source F} {spec : CompressionIntrinsics.AliasSpec}
    (field : Gadgets.FieldCompatible F) (kernel : KernelPrimSpec.KernelPrimContracts s.world)
    (io : WitnessIO.IxVMIOWorld s.world)
    (checked : publicEntryOk P cert plan i program s spec = true)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    let internal := StructuredEntry.functionsOnly P
    ∃ (root : Fir.FunId) (fd : Fir.Fun) (d : AggrStreamABI.Layout) (slot : CtorSlot)
      (b : BytesLayout) (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue F)
      (args : List (SourceValue F)) (readHeap mid : Heap F),
      P.exports[i]? = some root ∧ internal.fun? root = some fd ∧ root < internal.size ∧
      (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
      layoutFor program root Entry.envelope.slots.length = .ok d ∧
      RecursiveFirInput.resolveLayouts internal cert root d.core = some (slot, b) ∧
      EvalFn s.world (Lower.qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧
      Heap.Extends readHeap mid ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      BTVRs internal cert plan (bigFast internal cert) mid
        (paramBigReps cert plan (bigFast internal cert) root fd)
        (encodeEnvelopeArgs internal slot b ns nc bs) args ∧
      ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
        (encodeEnvelopeArgs internal slot b ns nc bs) ∧
      EvalFn s.world (Lower.qualified (Lower.funName root)) args mid (.field 1) h' ∧
      RootArgsOk program root mid args := by
  let I := StructuredEntry.functionsOnly P
  cases ex : P.exports[i]? with
  | none => simp [publicEntryOk, ex] at checked
  | some root =>
    cases lay : layoutFor program root Entry.envelope.slots.length with
    | error e => simp [publicEntryOk, ex, lay] at checked
    | ok d =>
      cases desc : RecursiveFirInput.resolveLayouts I cert root d.core with
      | none =>
        simp [publicEntryOk, ex, lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc]
          at checked
      | some ds =>
        rcases ds with ⟨slot, b⟩
        unfold publicEntryOk at checked
        dsimp only at checked
        rw [ex] at checked
        simp only [lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc, Bool.and_eq_true,
          decide_eq_true_eq] at checked
        obtain ⟨⟨⟨⟨hc, flags⟩, stark⟩, gen⟩, ac⟩ := checked
        obtain ⟨size, ret, boxed, dn, bn, wrapped, an, target, pass⟩ := flags
        have ingress : CheckedEnvelopeIngress program s d root i :=
          ⟨lay, boxed, dn, bn, stark, gen⟩
        obtain ⟨_, bs, raw, sd, cd, blob, readHeap, mid, read, ext1, stream, ext2, hd, hcl,
          input, oblob, call⟩ :=
          AggrStreamABI.envelope_alias_calls_selected_ord ingress field kernel io wrapped ac an
            target pass ev
        cases selected : (StructuredEntry.functionsOnly P).fun? root with
        | none => simp [envelopeFirInputsOk, selected] at hc
        | some fd =>
          simp only [envelopeFirInputsOk, selected, Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨_, descEq, reps, shapes⟩, dig⟩, lists⟩ := hc
          obtain ⟨value, shape⟩ :=
            AggrStreamABI.tailObjBytes_btvr (enc := TypedBackward.dummyEnc) lists (descEq ▸ input)
          obtain ⟨ns, ps, dsv, vs⟩ := RecursiveFirInput.inputDigest_sound dig hd
          obtain ⟨nc, pc, dcv, vc⟩ := RecursiveFirInput.inputDigest_sound dig hcl
          refine ⟨root, fd, d, slot, b, ns, nc, bs, raw, [sd, cd, blob], readHeap, mid,
            rfl, selected, size, ret, lay, desc, read, ext1, stream, ext2, ps, pc, ?_, ?_, call,
            envelopeRootArgsOk lay hd hcl oblob⟩
          · rw [reps]
            exact .cons dsv (.cons dcv (.cons value .nil))
          · rw [shapes]
            exact .cons vs (.cons vc (.cons shape .nil))

/-- For Goldilocks all remaining library premises are checks on the same prepared source. -/
theorem publicEntryOk_goldilocks_ord {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {i : Nat} {program : Generic.Program Nat} {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    {spec : CompressionIntrinsics.AliasSpec}
    (checked : publicEntryOk P cert plan i program s spec = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (blake : Blake3Spec.checkBlake3World s = true) (io : WitnessIO.checkIxvmIOFunctions s = true)
    {allowed claim : SourceValue Aiur.Library.U32.Goldilocks.F}
    {h h' : Heap Aiur.Library.U32.Goldilocks.F}
    (ev : EvalFn s.world Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    let internal := StructuredEntry.functionsOnly P
    ∃ (root : Fir.FunId) (fd : Fir.Fun) (d : AggrStreamABI.Layout) (slot : CtorSlot)
      (b : BytesLayout) (ns nc : List Nat) (bs : List UInt8)
      (raw : SourceValue Aiur.Library.U32.Goldilocks.F)
      (args : List (SourceValue Aiur.Library.U32.Goldilocks.F))
      (readHeap mid : Heap Aiur.Library.U32.Goldilocks.F),
      P.exports[i]? = some root ∧ internal.fun? root = some fd ∧ root < internal.size ∧
      (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
      layoutFor program root Entry.envelope.slots.length = .ok d ∧
      RecursiveFirInput.resolveLayouts internal cert root d.core = some (slot, b) ∧
      EvalFn s.world (Lower.qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧
      Heap.Extends readHeap mid ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      BTVRs internal cert plan (bigFast internal cert) mid
        (paramBigReps cert plan (bigFast internal cert) root fd)
        (encodeEnvelopeArgs internal slot b ns nc bs) args ∧
      ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
        (encodeEnvelopeArgs internal slot b ns nc bs) ∧
      EvalFn s.world (Lower.qualified (Lower.funName root)) args mid (.field 1) h' ∧
      RootArgsOk program root mid args :=
  publicEntryOk_sound_ord TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernel)
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check blake) io) checked ev

/-- info: 'IxCC.AiurBackend.AggrEnvelopeFirPublic.publicEntryOk_goldilocks_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms publicEntryOk_goldilocks_ord

end IxCC.AiurBackend.AggrEnvelopeFirPublic

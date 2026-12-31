import IxCCAiur.AggrEnvelopeFirPublic
import IxCCAiur.BigNatBoundChain
import IxCCAiur.CertifiedPassChain
import IxCCAiur.CompiledSourceLink
import IxCCAiur.CompiledPackageBinding

/-! # Boxed `Obj::N(1)` return ABI and end-to-end soundness for the filtered aggregation envelope

When the aggregation envelope root is compiled under `filterCertifiedProposals`, shape inference
may assign its return slot `.any` (`Obj`) rather than a scalar `Field`. This module provides
the boxed-return bridge (`objBridge`), acceptance wrapper (`objWrapper` asserting `Obj::N(1)`),
and the complete backward soundness chain from `EvalFn` / `NativeBound` through
`BigNatBoundChain.btvr_obj_nat_eq_one`, `FirPassCompose.FirChain`, `Recheck.runFir`, and
`CompiledSourceLink` to `AggrEnvelope.verify = 1`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.AggrEnvelopeObjReturn

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 callableIndexFast)
open IxVM.Refinement (digest8Value)
open Lower (Fn qualified qualifyExprF funName entryName litE vE callE letE seqE assertion objQName)
open Gadgets (WorldHasFn FieldCompatible)
open WitnessIO (IxVMIOWorld ByteStreamRel TailObjBytes checkStarkIOFunctions
  streamToObjSpineFn streamToObjSpineName streamToTailObjByteListFn streamToTailObjByteListName
  streamToTailObjByteList_sound)
open KernelPrimSpec (KernelPrimContracts evalExprN_call1_inv evalExprN_call2_inv
  evalExprN_call3_inv evalExprN_assertEq_inv)
open Backward
open Fir (Program FunId Fun)
open Fir.Shape (ShapeCert ValsOk)
open Schedule (CircuitSchedule)
open TypedLower (LoweredProgram)
open TypedGadgets (fieldCompatible64_goldilocks)
open TypedBackward (dummyEnc)
open BigNatLower (BigNatPlan)
open BigNatWholeProof
open BigNatChainBridge (BigBoundSoundRelative)
open BigNatBoundChain (btvr_obj_nat_eq_one)
open RecursiveFirInput (CtorSlot BytesLayout PublicWords SourceCtors
  sourceLayoutOk srcDigest srcBytes)
open AggrStreamABI (Entry readSlot byteConverter envelopeFirInputsOk encodeEnvelopeArgs)
open CertifiedPassChain
open CompiledSourceLink
open CompiledPackageBinding
open CompiledVerifierIngress

/-! ## Section 1: Boxed-Return Bridge, Wrapper, and Ingress Soundness -/

private def publicParams : List (String × Lower.Ty) :=
  [("allowed_digest", .array .field 8), ("out_claim_digest", .array .field 8)]

/-- Bridge calling the selected aggregation root when its return type is boxed `Obj`. -/
def objBridge (d : AggrStreamABI.Layout) (root : FunId) : Fn :=
  { name := Entry.envelope.bridgeName
    params := publicParams ++ [("envelope", WitnessIO.byteStreamTy)]
    result := Lower.objTy
    body := callE (funName root)
      [RecursiveEntry.checkedDigest d.core "allowed_digest",
       RecursiveEntry.checkedDigest d.core "out_claim_digest",
       callE (byteConverter d).name [vE "envelope"]] }

/-- Wrapper reading the envelope stream, invoking `objBridge`, and asserting `Obj::N(1)`. -/
def objWrapper (i : Nat) : Fn :=
  let call := callE (qualified Entry.envelope.bridgeName)
    [vE "allowed_digest", vE "out_claim_digest", vE "envelope"]
  let done := letE "accepted" call
    (seqE (.builtin (.assertEq (assertion "aggregation step rejected"))
      [vE "accepted", Lower.natE (litE 1)]) (.tuple []))
  { name := entryName i
    params := publicParams
    result := .tuple []
    body := letE "envelope" (callE (qualified readSlot.name) [litE 0, litE 0]) done }

/-- Generated helper functions checked in the prepared source for the boxed-return envelope ABI. -/
def objFunctions (d : AggrStreamABI.Layout) (root : FunId) (i : Nat) : List Fn :=
  let spine := if d.boxedTail then [streamToObjSpineFn d.core.bytes] else []
  spine ++ [ParamsEntry.checkU32Fn, byteConverter d, readSlot, objBridge d root, objWrapper i]

section BoxedIngress

variable {K : Type} [Field K] [DecidableEq K]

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

private theorem read_objEnvelope_and_assert {s : Generic.Source K} {i : Nat}
    (field : FieldCompatible K) (io : IxVMIOWorld s.world) (stark : checkStarkIOFunctions s = true)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (slot : World.checkFunction s readSlot = true)
    (checked : World.checkFunction s (objWrapper i) = true)
    {ds dc : SourceValue K} {h h' : Heap K}
    (ev : EvalFn s.world (qualified (entryName i)) [ds, dc] h (.tuple []) h') :
    ∃ (bs : List UInt8) (v : SourceValue K) (readHeap : Heap K),
      EvalFn s.world (qualified readSlot.name) [.field 0, .field 0] h v readHeap ∧
      Heap.Extends h readHeap ∧ ByteStreamRel readHeap bs v ∧
      EvalFn s.world (qualified Entry.envelope.bridgeName) [ds, dc, v] readHeap
        (.construct objQName "N" [.field (1 : K)]) h' := by
  have hwrap := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified (objWrapper i).name) checked
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF K (objWrapper i).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    rfl
  obtain ⟨_, body⟩ := evalFnN_plain_inv hwrap plain evN
  have readName : Lower.qualifyName (qualified readSlot.name) = qualified readSlot.name := by decide
  have bridgeName : Lower.qualifyName (qualified Entry.envelope.bridgeName) =
      qualified Entry.envelope.bridgeName := by decide
  have objNameEq : Lower.qualifyName Lower.objName = objQName := by decide
  simp only [objWrapper, publicParams, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
    letE, seqE, callE, vE, litE, Lower.natE, Lower.mk, Generic.Expr.map, Generic.Pattern.map,
    List.map, Option.map_some, Nat.cast_zero, Nat.cast_one, readName, bridgeName, objNameEq] at body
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
  obtain ⟨_, _, _, test, rhs, equal, _⟩ := evalExprN_assertEq_inv assertion
  obtain ⟨value, rfl⟩ := evalExprN_var_inv test
  simp at value
  subst value
  cases rhs with
  | construct hargs =>
    cases hargs with
    | cons hlit hnil =>
      cases hnil
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv hlit
      have hinst : instanceName [] objQName (some []) = objQName := by decide
      rw [hinst] at equal
      subst equal
      cases done with | tuple empty =>
      cases empty
      exact ⟨bs, v, _, callRead.toEvalFn, ext, bytes, call.toEvalFn⟩

private theorem objEnvelope_bridge_sound {s : Generic.Source K} (d : AggrStreamABI.Layout)
    (id : FunId) (tailBoxed : d.boxedTail = true)
    (digestLocal : Lower.hasDoubleColon d.core.digest.enumName.toList = false)
    (enumLocal : Lower.hasDoubleColon d.core.bytes.enumName.toList = false)
    (spineLocal : Lower.hasDoubleColon (streamToObjSpineName d.core.bytes).toList = false)
    (outerLocal : Lower.hasDoubleColon (streamToTailObjByteListName d.core.bytes d.boxedBytes).toList = false)
    (field : FieldCompatible K) (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (spine : World.checkFunction s (streamToObjSpineFn d.core.bytes) = true)
    (outer : World.checkFunction s (byteConverter d) = true)
    (checked : World.checkFunction s (objBridge d id) = true)
    {bs : List UInt8} {ds dc v r : SourceValue K} {h h' : Heap K} (input : ByteStreamRel h bs v)
    (ev : EvalFn s.world (qualified Entry.envelope.bridgeName) [ds, dc, v] h r h') :
    ∃ sd cd blob mid, Heap.Extends h mid ∧ RecursiveEntry.InputDigest d.core mid ds sd ∧
      RecursiveEntry.InputDigest d.core mid dc cd ∧ TailObjBytes d.core.bytes d.boxedBytes mid bs blob ∧
      EvalFn s.world (qualified (funName id)) [sd, cd, blob] mid r h' := by
  have check (f : Fn) (ok : World.checkFunction s f = true) :
      WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF K f.body) :=
    World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name) ok
  have conversion : byteConverter d = streamToTailObjByteListFn d.core.bytes d.boxedBytes := by
    simp [byteConverter, tailBoxed]
  have outerBody := check (byteConverter d) outer
  rw [conversion] at outerBody
  have spineBody := check _ spine
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  let arguments : List Lower.Expr := [RecursiveEntry.checkedDigest d.core "allowed_digest",
      RecursiveEntry.checkedDigest d.core "out_claim_digest",
      callE (byteConverter d).name [vE "envelope"]]
  have bodyEq : (objBridge d id).body = callE (funName id) arguments := rfl
  have plain : Lower.isPlainExpr (qualifyExprF K (objBridge d id).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF, bodyEq]
    simp [arguments, callE, vE, Lower.isPlainExpr, Lower.isPlainList, plainCheckedDigest]
  obtain ⟨_, run⟩ := evalFnN_plain_inv (check _ checked) plain evN
  rw [bodyEq] at run
  have qc : qualifyExprF K (callE (funName id) arguments) =
      .call (qualified (funName id)) (some []) (arguments.map (qualifyExprF K)) := by
    simp [callE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
      Lower.qualifyName_funName, List.map_map, Function.comp_def]
  rw [qc] at run
  simp only [arguments, List.map_cons, List.map_nil] at run
  obtain ⟨_, _, _, _, _, _, _, _, e0, e1, e2, call⟩ := evalExprN_call3_inv run
  have wordBody : WorldHasFn s.world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF K ParamsEntry.checkU32Body) := by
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
  simp only [callE, vE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, List.map,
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

private theorem localName_of_noColon (name : String) (localName : ':' ∉ name.toList) :
    Lower.hasDoubleColon name.toList = false :=
  Lower.hasDoubleColon_false_of_no_colon fun _ hc eq => localName (eq ▸ hc)

private theorem spineNames_local (d : WitnessIO.DataByteListDesc) (boxed : Bool)
    (localName : ':' ∉ d.enumName.toList) :
    Lower.hasDoubleColon (streamToObjSpineName d).toList = false ∧
      Lower.hasDoubleColon (streamToTailObjByteListName d boxed).toList = false := by
  constructor
  · apply localName_of_noColon
    simp [streamToObjSpineName, String.toList_append, localName]
  · apply localName_of_noColon
    cases boxed <;>
      simp [streamToTailObjByteListName, String.toList_append, localName]

/-- Checked prepared-source ingress for the boxed-return (`Obj::N(1)`) aggregation envelope ABI. -/
structure CheckedObjEnvelopeIngress (s : Generic.Source K)
    (d : AggrStreamABI.Layout) (root : FunId) (i : Nat) : Prop where
  wordCount : d.core.wordTypes.length = 8
  boxedTail : d.boxedTail = true
  digestName : ':' ∉ d.core.digest.enumName.toList
  listName : ':' ∉ d.core.bytes.enumName.toList
  reader : checkStarkIOFunctions s = true
  generated : (objFunctions d root i).all (World.checkFunction s) = true

/-- Accepted boxed-return call reaching `Prog::f<root>` on the two digests and envelope bytes,
returning `Obj::N(1)`. -/
def ObjEnvelopeAcceptedCall (world : World K) (d : AggrStreamABI.Layout) (root : FunId)
    (allowedDigest outClaimDigest : SourceValue K) (h h' : Heap K) : Prop :=
  d.core.wordTypes.length = 8 ∧
  ∃ (bs : List UInt8) (raw allowed claim blob : SourceValue K) (readHeap mid : Heap K),
    EvalFn world (qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
    Heap.Extends h readHeap ∧ ByteStreamRel readHeap bs raw ∧ Heap.Extends readHeap mid ∧
    RecursiveEntry.InputDigest d.core mid allowedDigest allowed ∧
    RecursiveEntry.InputDigest d.core mid outClaimDigest claim ∧
    TailObjBytes d.core.bytes d.boxedBytes mid bs blob ∧
    EvalFn world (qualified (funName root)) [allowed, claim, blob] mid
      (.construct objQName "N" [.field (1 : K)]) h'

theorem objEnvelope_alias_calls_selected {s : Generic.Source K} {d : AggrStreamABI.Layout}
    {root : FunId} {i : Nat}
    (checks : CheckedObjEnvelopeIngress s d root i) (field : FieldCompatible K)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = Entry.envelope.publicName)
    (target : spec.targetEntry = qualified (entryName i)) (pass : spec.assertOk = false)
    {allowed claim : SourceValue K} {h h' : Heap K}
    (ev : EvalFn s.world Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    ObjEnvelopeAcceptedCall s.world d root allowed claim h h' := by
  rw [← publicName] at ev
  have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped aliasChecked ev
  simp only [pass, Bool.false_eq_true, ite_false, target] at inner
  have all := List.all_eq_true.mp checks.generated
  have contain (f : Fn) (member : f ∈
      [streamToObjSpineFn d.core.bytes, ParamsEntry.checkU32Fn, byteConverter d, readSlot,
       objBridge d root, objWrapper i]) : World.checkFunction s f = true :=
    all f (by simpa [objFunctions, checks.boxedTail] using member)
  obtain ⟨bs, v, readHeap, read, ext, bytes, call⟩ :=
    read_objEnvelope_and_assert field io checks.reader (contain _ (by simp))
      (contain _ (by simp)) (contain _ (by simp)) inner
  obtain ⟨spineLocal, outerLocal⟩ := spineNames_local d.core.bytes d.boxedBytes checks.listName
  obtain ⟨sd, cd, blob, mid, ext', hsd, hcd, hblob, selected⟩ := objEnvelope_bridge_sound d root
    checks.boxedTail (localName_of_noColon _ checks.digestName) (localName_of_noColon _ checks.listName)
    spineLocal outerLocal field ops io (contain _ (by simp)) (contain _ (by simp))
    (contain _ (by simp)) (contain _ (by simp)) bytes call
  exact ⟨checks.wordCount, bs, v, sd, cd, blob, readHeap, mid, read, ext, bytes,
    ext', hsd, hcd, hblob, selected⟩

/-- FIR-level boxed-return call reaching `Prog::f<root>` with `BTVRs`, `ValsOk`, and
`Obj::N(1)` return value. -/
def ObjEnvelopeFirCall (world : World K) (P : Program) (cert : ShapeCert)
    (plan : BigNatPlan) (i root : Nat) (digest : CtorSlot) (b : BytesLayout)
    (allowed claim : SourceValue K) (h h' : Heap K) (exports : List FunId := P.exports) : Prop :=
  ∃ (fd : Fun) (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue K)
    (args : List (SourceValue K)) (readHeap mid : Heap K),
    P.fun? root = some fd ∧ exports[i]? = some root ∧
    EvalFn world (qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
    Heap.Extends h readHeap ∧ ByteStreamRel readHeap bs raw ∧ Heap.Extends readHeap mid ∧
    PublicWords allowed ns ∧ PublicWords claim nc ∧
    BTVRs P cert plan (bigFast P cert) mid (paramBigReps cert plan (bigFast P cert) root fd)
      (encodeEnvelopeArgs P digest b ns nc bs) args ∧
    ValsOk cert dummyEnc (cert.fn root).params (encodeEnvelopeArgs P digest b ns nc bs) ∧
    EvalFn world (qualified (funName root)) args mid (.construct objQName "N" [.field (1 : K)]) h'

theorem ObjEnvelopeAcceptedCall.firInputs {world : World K} {d : AggrStreamABI.Layout}
    {i root : Nat} {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {digest : CtorSlot} {b : BytesLayout} {exports : List FunId}
    (inputs : envelopeFirInputsOk P cert plan i root d digest b exports = true)
    {allowed claim : SourceValue K} {h h' : Heap K}
    (run : ObjEnvelopeAcceptedCall world d root allowed claim h h') :
    ObjEnvelopeFirCall world P cert plan i root digest b allowed claim h h' exports := by
  cases selected : P.fun? root with
  | none => simp [envelopeFirInputsOk, selected] at inputs
  | some fd =>
    simp only [envelopeFirInputsOk, selected, Bool.and_eq_true, decide_eq_true_eq] at inputs
    obtain ⟨⟨⟨exported, desc, reps, shapes⟩, dig⟩, lists⟩ := inputs
    obtain ⟨_, bs, raw, sd, cd, blob, readHeap, mid, read, ext1, stream, ext2, hd, hc, input, call⟩ := run
    obtain ⟨value, shape⟩ := AggrStreamABI.tailObjBytes_btvr (enc := dummyEnc) lists (desc ▸ input)
    obtain ⟨ns, ps, ds, vs⟩ := RecursiveFirInput.inputDigest_sound dig hd
    obtain ⟨nc, pc, dc, vc⟩ := RecursiveFirInput.inputDigest_sound dig hc
    refine ⟨fd, ns, nc, bs, raw, [sd, cd, blob], readHeap, mid, selected, exported,
      read, ext1, stream, ext2, ps, pc, ?_, ?_, call⟩
    · rw [reps]
      exact .cons ds (.cons dc (.cons value .nil))
    · rw [shapes]
      exact .cons vs (.cons vc (.cons shape .nil))

end BoxedIngress

/-! ## Section 2: Whole-Entry Certified Chain and End-to-End Soundness for Boxed `Obj::N(1)` Return -/

private theorem big_bound_run_obj_one {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {bindings : List (FunId × String)}
    {world : World Fp}
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false) (hbc : bigCoreProgram P cert plan = true)
    {bindSlope bindSlack : Nat}
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    (retObj : retBigRep cert plan (bigFast P cert) f = .base .obj)
    {vs : List Fir.Val} {ws : List (SourceValue Fp)} {h h' : Heap Fp}
    (reps : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (valid : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h (.construct objQName "N" [.field (1 : Fp)]) h') :
    ∃ k, Fir.run P k f vs = .ok (.lit (.nat 1)) := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  have hbudOn := bigPtrEqClockBudgetOn_none P cert sched plan (none : Option (Heap Fp))
  have hHook : BigBoundHook P cert plan world (bindings.map Prod.fst) none := by
    intro g hg gd hfunG _ d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' evFn'
    obtain ⟨⟨g', chip⟩, hmem, hgf⟩ := List.mem_map.mp hg
    dsimp only at hgf
    subst hgf
    obtain ⟨_, hchip, hbody, hred⟩ := hBound g' chip hmem
    obtain ⟨v, hspec, hbtvr⟩ := hchip gd hfunG d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' (hred d' ws' h1 r1 h2 evFn')
    obtain ⟨k, _, hrun⟩ := hbody d' vs' v hspec
    exact ⟨k, v, trivial, by rwa [IxCC.Fir.run_eq] at hrun, hbtvr⟩
  obtain ⟨k, v, _, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound fieldCompatible64_goldilocks lw ps hbc hbudOn hHook
      (fun d' _ => eval_tCodeBigE_sound_N fieldCompatible64_goldilocks lw ps hbc hbudOn hHook d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h (.construct objQName "N" [.field (1 : Fp)]) h'
      reps valid evN (HeapBelow.none h')
  rw [retObj] at hbtvr
  exact ⟨k, by rw [IxCC.Fir.run_eq]; exact btvr_obj_nat_eq_one fieldCompatible64_goldilocks hbtvr ▸ hcall⟩

private theorem publicWords_length {pub : SourceValue Fp} {ns : List Nat}
    (h : PublicWords pub ns) : ns.length = 8 := by
  have := h.length_eq
  simpa using this.symm

/-- **Certified Whole-Entry Compilation Bundle for the Filtered Aggregation Envelope with
Boxed `Obj::N(1)` Return** over `Driver.TypedLinked`. -/
structure CertifiedAggregationObjLinked (front : Driver.Front) (i : Nat) where
  levels : Recheck.FrontFir
  rechecked : Recheck.runFir front.cfg front.input.program front.cert = .ok levels
  address : Ixon.Address
  sourceId : Src.CId
  sourceRoot : levels.src.roots[i]? = some (address, sourceId)
  root : FunId
  exported : levels.fir.exports[i]? = some root
  P1 : Program
  P2 : Program
  P3 : Program
  P4 : Program
  fplan : FuelErase.FuelPlan
  minFuel : Nat
  isDead : Key.CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirPassCompose.FirChain levels.fir P1 P2 P3 P4 fplan minFuel isDead origOf
  retained : fplan.get? root = none
  exportedP4 : P4.exports[i]? = some root
  sizedP4 : root < (StructuredEntry.functionsOnly P4).size
  shape : ShapeCert
  sched : CircuitSchedule
  lpBig : LoweredProgram
  linked : Driver.TypedLinked
  firWorkEq : linked.firWork = P4
  opts : CertifiedBuildOptions
  gate : checkCertifiedLinked linked opts (StructuredEntry.functionsOnly P4) shape = true
  returnObj : retBigRep shape linked.bigNatPlan
    (bigFast (StructuredEntry.functionsOnly P4) shape) root = .base .obj
  spec : CompressionIntrinsics.AliasSpec
  aliasWrapped : spec.hasWrapper = true
  aliasChecked : CompressionIntrinsics.checkAliasEntry linked.prepared.environment.source spec = true
  aliasPublic : spec.entry = Entry.envelope.publicName
  aliasTarget : spec.targetEntry = qualified (entryName i)
  aliasPass : spec.assertOk = false
  aggrLayout : AggrStreamABI.Layout
  ingress : CheckedObjEnvelopeIngress linked.prepared.environment.source aggrLayout root i
  digest : CtorSlot
  bytes : BytesLayout
  firInputs : envelopeFirInputsOk (StructuredEntry.functionsOnly P4) shape
    linked.bigNatPlan i root aggrLayout digest bytes P4.exports = true
  ctors : SourceCtors
  sourceLayout : sourceLayoutOk levels (StructuredEntry.functionsOnly P4) digest bytes ctors = true
  wBig : World Fp
  bindings : List (FunId × String)
  bindSlope : Nat
  bindSlack : Nat
  bigWorld : BigLoweredWorld (StructuredEntry.functionsOnly P4) shape sched lpBig linked.bigNatPlan
    wBig (bindings.map Prod.fst)
  boundSound : ∀ g chip, (g, chip) ∈ bindings →
    BigBoundSoundRelative (StructuredEntry.functionsOnly P4) shape linked.bigNatPlan wBig g chip
      bindSlope bindSlack
  postPasses : ∀ (args : List (SourceValue Fp)) (mid : Heap Fp),
    PostBigNatChain linked.prepared.environment.source.world wBig root args mid
      (.construct objQName "N" [.field (1 : Fp)])

/-- FIR soundness for a certified boxed-return (`Obj::N(1)`) aggregation envelope build. -/
theorem CertifiedAggregationObjLinked.fir_sound {front : Driver.Front} {i : Nat}
    (c : CertifiedAggregationObjLinked front i)
    {allowed claim : SourceValue Fp} {h h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue Fp)
      (readHeap : Heap Fp) (steps : Nat),
      EvalFn c.linked.prepared.environment.source.world
        (qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ ByteStreamRel readHeap bs raw ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      Fir.run (StructuredEntry.functionsOnly c.P4) steps c.root
        (encodeEnvelopeArgs (StructuredEntry.functionsOnly c.P4)
          c.digest c.bytes ns nc bs) = .ok (.lit (.nat 1)) := by
  obtain ⟨_, _, hne, hcore, hkern, hbl, hio, _⟩ := checkCertifiedLinked_spec c.gate
  have selected := objEnvelope_alias_calls_selected c.ingress
    fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks hkern)
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check hbl) hio)
    c.aliasWrapped c.aliasChecked c.aliasPublic c.aliasTarget c.aliasPass ev
  obtain ⟨fd, ns, nc, bs, raw, args, readHeap, mid, hfun, _, read, ext1, stream, _,
    pubA, pubC, reps, vals, call⟩ := selected.firInputs c.firInputs
  obtain ⟨hBig', callBig⟩ := (c.postPasses args mid).backward call
  obtain ⟨steps, hrun⟩ := big_bound_run_obj_one c.bigWorld hne hcore c.boundSound
    hfun c.sizedP4 c.returnObj reps vals callBig
  exact ⟨ns, nc, bs, raw, readHeap, steps, read, ext1, stream, pubA, pubC, hrun⟩

/-- Source-level soundness for a certified boxed-return (`Obj::N(1)`) aggregation envelope build
(zero-fuel-erase production path). -/
theorem CertifiedAggregationObjLinked.source_sound_of_noFuelErase {front : Driver.Front} {i : Nat}
    (c : CertifiedAggregationObjLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    {allowed claim : SourceValue Fp} {h h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue Fp) (readHeap : Heap Fp),
      EvalFn c.linked.prepared.environment.source.world
        (qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ ByteStreamRel readHeap bs raw ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      let args := [srcDigest c.ctors ns, srcDigest c.ctors nc, srcBytes c.ctors bs]
      ((∃ k' v, Src.run c.levels.src k' c.sourceId args = .ok v ∧ c.levels.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run c.levels.src k' c.sourceId args = .stuck) := by
  obtain ⟨ns, nc, bs, raw, readHeap, steps, read, ext1, stream, pubA, pubC, hrun⟩ := c.fir_sound ev
  refine ⟨ns, nc, bs, raw, readHeap, read, ext1, stream, pubA, pubC, ?_⟩
  have hchainAny : FirPassCompose.FirChain c.levels.fir c.P1 c.P2 c.P3 c.P4
      c.fplan steps c.isDead c.origOf :=
    ⟨Or.inl hNoFuel, c.firChain.dead, c.firChain.poly, c.firChain.split⟩
  exact AggrEnvelopeFirPublic.source_of_checked_fir_call c.rechecked hchainAny c.sourceRoot
    c.exported c.retained covered c.sourceLayout (publicWords_length pubA)
    (publicWords_length pubC) (Nat.le_refl steps) hrun

/-- Evaluation-to-Lean soundness for a certified boxed-return (`Obj::N(1)`) aggregation envelope:
eliminates `.stuck` via `AggrEnvelopeRootSat` and yields `AggrEnvelope.verify = 1`. -/
theorem CertifiedAggregationObjLinked.eval_sound {front : Driver.Front} {i : Nat}
    (c : CertifiedAggregationObjLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    (hsat : AggrEnvelopeRootSat c.levels.src c.sourceId c.ctors)
    {a b : Digest8} {h h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      Entry.envelope.publicName [digest8Value a, digest8Value b] h (.tuple []) h') :
    ∃ (bs : List UInt8),
      AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b) (WireBridge.ofBytes bs) = 1 := by
  obtain ⟨ns, nc, bs, _, _, _, _, _, pubA, pubB, hsrc⟩ :=
    c.source_sound_of_noFuelErase hNoFuel covered ev
  exact ⟨bs, aggrEnvelope_verify_eq_one_of_src_run hsat pubA pubB hsrc⟩

/-- Full package-to-Lean `NativeBound` for a certified boxed-return (`Obj::N(1)`) aggregation
envelope build. -/
theorem CertifiedAggregationObjLinked.package_native_bound {front : Driver.Front} {i : Nat}
    (c : CertifiedAggregationObjLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    (hsat : AggrEnvelopeRootSat c.levels.src c.sourceId c.ctors)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source Entry.envelope.publicName id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes : ByteArray}
    {pinnedPkgDigest pinnedVkDigest : Ixon.Address}
    (hb : buildExportedOf c.linked.prepared.environment.source
      Entry.envelope.publicName groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [Entry.envelope.publicName] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledPackagePin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    NativeBound key sys T entryIdx (fun a b =>
      ∃ (bs : List UInt8),
        AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b)
          (WireBridge.ofBytes bs) = 1) :=
  compiled_package_consumer_bound hb hex hk hsys hdec hfixed hroot hpin _ fun ev =>
    c.eval_sound hNoFuel covered hsat ev

end IxCC.AiurBackend.AggrEnvelopeObjReturn

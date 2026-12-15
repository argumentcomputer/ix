import IxCCAiur.CertifiedEntryGate
import IxCCAiur.DirectEntryOrd

/-! # Certified aggregation envelope with an unboxed byte-list tail

An accepted call reading witness slot zero determines both public digests and an
address-ordered list of bytes. The public alias, shape, and source-layout
checks are shared with the boxed envelope ABI. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.AggrStreamABI

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open WitnessIO KernelPrimSpec Backward
open Lower (qualified qualifyExprF qualifyName)
open Gadgets (WorldHasFn FieldCompatible)
open HeapOrdered (HeapOrdered SpineOrd)
open private plainCheckedDigestOrd readEnvelopeAssert localName_of_noColon' from IxCCAiur.AggrEnvelopeOrd
open private byteVar_ord from IxCCAiur.RecursiveEntryOrd
open private digest_aligned bytes_aligned publicWords_length from IxCCAiur.CertifiedPassChain

variable {F : Type} [Field F] [DecidableEq F]

private theorem envelope_bridge_plain {s : Generic.Source F} (d : Layout) (id : Fir.FunId)
    (tailPlain : d.boxedTail = false) (headPlain : d.boxedBytes = false)
    (digestLocal : Lower.hasDoubleColon d.core.digest.enumName.toList = false)
    (enumLocal : Lower.hasDoubleColon d.core.bytes.enumName.toList = false)
    (helperLocal : Lower.hasDoubleColon (streamToDataByteListName d.core.bytes).toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (outer : World.checkFunction s (byteConverter d) = true)
    (checked : World.checkFunction s (bridge .envelope d id) = true)
    {bs : List UInt8} {ds dc v r : SourceValue F} {h h' : Heap F} (input : ByteStreamRel h bs v)
    (ev : EvalFn s.world (qualified Entry.envelope.bridgeName) [ds, dc, v] h r h') :
    ∃ sd cd blob mid, Heap.Extends h mid ∧ RecursiveEntry.InputDigest d.core mid ds sd ∧
      RecursiveEntry.InputDigest d.core mid dc cd ∧
      RecursiveEntry.InputBytes d.core mid bs blob ∧ SpineOrd mid mid.length blob ∧
      EvalFn s.world (qualified (Lower.funName id)) [sd, cd, blob] mid r h' := by
  have check (f : Lower.Fn) (ok : World.checkFunction s f = true) :
      WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body) :=
    World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name) ok
  have conversion : byteConverter d = RecursiveEntry.byteConverter d.core := by
    simp [byteConverter, tailPlain, headPlain]
  have outerBody := check (byteConverter d) outer
  rw [conversion] at outerBody
  have byteName : (RecursiveEntry.byteConverter d.core).name = streamToDataByteListName d.core.bytes ∧
      (RecursiveEntry.byteConverter d.core).params.map Prod.fst = ["s"] := by
    cases hb : d.core.byteIsLimbs <;>
      simp [RecursiveEntry.byteConverter, hb, streamToDataByteListFn]
  rw [byteName.1, byteName.2] at outerBody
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
  rw [conversion, byteName.1] at e2
  obtain ⟨ext2, blobRep, blobOrd⟩ := byteVar_ord d.core enumLocal helperLocal
    field ops io outerBody (name := "envelope") (v := v) (by rfl)
    (input.mono (ext0.trans ext1)) e2
  have hd : RecursiveEntry.InputDigest d.core _ ds _ := ⟨xs, eqa, repa⟩
  have hc : RecursiveEntry.InputDigest d.core _ dc _ := ⟨ys, eqc, repc⟩
  exact ⟨_, _, _, _, (ext0.trans ext1).trans ext2, hd.mono (ext1.trans ext2), hc.mono ext2,
    blobRep, blobOrd, call.toEvalFn⟩


private def plainSpineOk (program : Generic.Program Nat) (root : Fir.FunId)
    (d : RecursiveEntry.Layout) : Bool :=
  match RecursiveEntry.inspectFields program root Entry.envelope.slots.length with
  | .error _ => false
  | .ok (_, head, tail) =>
    decide ((head = .field ∨ head = BigNatLower.limbsTy) ∧ tail = .ptr (.named d.bytes.enumName []))

omit [DecidableEq F] in
private theorem plainRootArgsOk {program : Generic.Program Nat} {root : Fir.FunId} {d : Layout}
    (layout : layoutFor program root Entry.envelope.slots.length = .ok d)
    (plain : plainSpineOk program root d.core = true) {mid : Heap F}
    {ds dc sd cd blob : SourceValue F}
    (hsd : RecursiveEntry.InputDigest d.core mid ds sd) (hcd : RecursiveEntry.InputDigest d.core mid dc cd)
    (ord : SpineOrd mid mid.length blob) : RootValOk.RootArgsOk program root mid [sd, cd, blob] := by
  obtain ⟨head, tail, fields⟩ := layoutFor_core layout
  obtain ⟨hhead, rfl⟩ :
      (head = .field ∨ head = BigNatLower.limbsTy) ∧ tail = .ptr (.named d.core.bytes.enumName []) := by
    simpa only [plainSpineOk, fields, decide_eq_true_eq] using plain
  have spec := RecursiveEntry.inspectFields_spec fields
  obtain ⟨f', hf', htys⟩ := spec.target
  intro f hf guard
  rw [hf'] at hf
  cases hf
  have one : Entry.envelope.slots.length = 1 := rfl
  rw [htys, one] at guard ⊢
  unfold RootValOk.ordParamsOk at guard
  simp only [Bool.and_eq_true] at guard
  obtain ⟨hS, hl⟩ := guard
  generalize RootValOk.reachEnums _ _ = S at hS hl
  simp only [List.replicate, RootValOk.ordTyOkList, Bool.and_eq_true] at hl
  obtain ⟨hD, -, hL, -⟩ := hl
  have headOk : ∀ (h : Heap F) (b : Nat) (v : SourceValue F),
      InlineFuseProof.ValOk program.enums h b head v := by
    intro h b v
    rcases hhead with rfl | rfl
    · exact (InlineFuseProof.ValOk_field _ _ _ _).mpr trivial
    · exact RootValOk.valOk_named_args _ _ _ _
  exact .cons (RecursiveEntry.valOk_inputDigest hS hD spec.digest hsd)
    (.cons (RecursiveEntry.valOk_inputDigest hS hD spec.digest hcd)
      (.cons (RootValOk.valOk_spine hL spec.bytes headOk ord) .nil))

open CertifiedPassChain
open BigNatWholeProof (paramBigReps bigFast retBigRep)
open RecursiveFirInput (CtorSlot BytesLayout)
open Fir.Shape (ShapeCert)

private def plainEnvelopeOk (P : Fir.Program) (cert : ShapeCert) (plan : BigNatLower.BigNatPlan) (i : Nat)
    (program : Generic.Program Nat) (s : Generic.Source F) (spec : CompressionIntrinsics.AliasSpec) : Bool :=
  let internal := StructuredEntry.functionsOnly P
  match P.exports[i]? with
  | none => false
  | some root =>
    match layoutFor program root Entry.envelope.slots.length, internal.fun? root with
    | .ok d, some fd =>
      match RecursiveFirInput.resolveLayouts internal cert root d.core with
      | none => false
      | some (slot, b) =>
        let fast := bigFast internal cert
        decide (d.boxedTail = false ∧ d.boxedBytes = false ∧ plainSpineOk program root d.core = true ∧
          root < internal.size ∧ (retBigRep cert plan fast root).isFieldNat = true ∧
          ':' ∉ d.core.digest.enumName.toList ∧ ':' ∉ d.core.bytes.enumName.toList ∧
          paramBigReps cert plan fast root fd =
            [.base (.data slot.dataId), .base (.data slot.dataId), .base (.data b.list.dataId)] ∧
          (cert.fn root).params = [.data slot.dataId, .data slot.dataId, .data b.list.dataId] ∧
          spec.hasWrapper = true ∧ spec.entry = Entry.envelope.publicName ∧
          spec.targetEntry = qualified (Lower.entryName i) ∧ spec.assertOk = false) &&
        RecursiveFirInput.digestOk internal cert plan fast d.core slot &&
        RecursiveFirInput.bytesOk internal cert plan fast d.core b &&
        checkStarkIOFunctions s && (functions .envelope d root i).all (World.checkFunction s) &&
        CompressionIntrinsics.checkAliasEntry s spec
    | _, _ => false

/-- Per-layout evidence from a rejected envelope gate. The checks use the same
inferred shape, reconstructed BigNat plan, linked functions, and public alias. -/
def envelopeDiagnostics (l : Driver.TypedLinked) (i : Nat) : Except String String := do
  let (_, plan) ← CertifiedEntryGate.entryBigLowering l
  let P := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let program := l.lowered.program
  let s := l.prepared.environment.source
  let some root := l.firWork.exports[i]? | throw s!"missing FIR export {i}"
  let some fd := P.fun? root | throw s!"missing root function {root}"
  let some spec := l.aliasSpec? | throw "missing public alias"
  let d ← layoutFor program root Entry.envelope.slots.length
  let some (slot, b) := RecursiveFirInput.resolveLayouts P cert root d.core
    | throw "source byte/digest constructors do not match the FIR layout"
  let fast := bigFast P cert
  let fns := (functionsDirect .envelope d root i).filter (!World.checkFunction s ·)
  return s!"boxedTail={d.boxedTail}, boxedHead={d.boxedBytes}, limbHead={d.core.byteIsLimbs}, \
    digestOk={RecursiveFirInput.digestOk P cert plan fast d.core slot}, \
    bytesOk={RecursiveFirInput.bytesOk P cert plan fast d.core b}, \
    headShape={repr b.head}, tailShape={repr b.tail}, digestShapes={repr slot.fields}, \
    paramReps={repr (paramBigReps cert plan fast root fd)}, \
    paramShapes={repr (cert.fn root).params}, fieldResult={(retBigRep cert plan fast root).isFieldNat}, \
    starkIO={checkStarkIOFunctions s}, unmatchedFunctions={fns.map (·.name)}, \
    aliasOk={CompressionIntrinsics.checkAliasEntry s spec}"

def Entry.toDirect (e : Entry) : DirectEntryOrd.DirectEntry :=
  ⟨e.bridgeName, e.rejected, e.slots⟩

private theorem layoutFor_core_eq {program : Generic.Program Nat} {root : Fir.FunId} {n : Nat}
    {d : Layout} {dCore : RecursiveEntry.Layout}
    (hA : layoutFor program root n = .ok d)
    (hR : RecursiveEntry.layoutFor program root n = .ok dCore) : d.core = dCore := by
  obtain ⟨head, tail, hf⟩ := layoutFor_core hA
  unfold RecursiveEntry.layoutFor RecursiveEntry.inspectLayout at hR
  simp only [hf, bind, Except.bind] at hR
  cases ht : (tail == (Ty.named d.core.bytes.enumName []).ptr) <;>
    simp only [ht, ↓reduceIte, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hR
  · cases hR
  · split at hR
    · exact Except.ok.inj hR
    · cases hR

private def directEnvelopeOk (P : Fir.Program) (cert : ShapeCert) (plan : BigNatLower.BigNatPlan)
    (i : Nat) (program : Generic.Program Nat) (s : Generic.Source F)
    (spec : CompressionIntrinsics.AliasSpec) : Bool :=
  match P.exports[i]? with
  | none => false
  | some root =>
    (layoutFor program root Entry.envelope.slots.length).isOk &&
    DirectEntryOrd.directEntryOk P cert plan i program s spec
      Entry.envelope.toDirect Entry.envelope.publicName

/-- The aggregation envelope ABI accepts boxed, plain-stream, and direct byte-list readers. -/
def envelopeAbi : EntryAbi := { aggrEnvelopeAbi with
  check := fun P cert plan i program s spec =>
    aggrEnvelopeAbi.check P cert plan i program s spec ||
    plainEnvelopeOk P cert plan i program s spec ||
    directEnvelopeOk P cert plan i program s spec
  sound := by
    intro P cert plan i program s spec a b h h' checked kernel blake io ev
    obtain hbp | hd := Bool.or_eq_true_iff.mp checked
    · obtain hb | hp := Bool.or_eq_true_iff.mp hbp
      · exact aggrEnvelopeAbi.sound hb kernel blake io ev
      let internal := StructuredEntry.functionsOnly P
      cases hex : P.exports[i]? with
      | none => simp [plainEnvelopeOk, hex] at hp
      | some root =>
        cases hl : layoutFor program root Entry.envelope.slots.length with
        | error e => simp [plainEnvelopeOk, hex, hl] at hp
        | ok d =>
          cases hf : internal.fun? root with
          | none => simp [plainEnvelopeOk, hex, hl, ← show internal = StructuredEntry.functionsOnly P from rfl, hf] at hp
          | some fd =>
            cases hs : RecursiveFirInput.resolveLayouts internal cert root d.core with
            | none => simp [plainEnvelopeOk, hex, hl, ← show internal = StructuredEntry.functionsOnly P from rfl, hf, hs] at hp
            | some pair =>
              rcases pair with ⟨slot, bytes⟩
              simp only [plainEnvelopeOk, hex, hl, ← show internal = StructuredEntry.functionsOnly P from rfl,
                hf, hs, Bool.and_eq_true, decide_eq_true_eq] at hp
              obtain ⟨⟨⟨⟨⟨flags, dig⟩, shape⟩, stark⟩, generated⟩, aliasCheck⟩ := hp
              obtain ⟨tail, head, plainSpine, size, ret, digestName, listName, reps, shapes, wraps, name, tgt, pass⟩ := flags
              have eval : EvalFn s.world Entry.envelope.publicName [a, b] h (.tuple []) h' := ev
              rw [← name] at eval
              have inner := CompressionIntrinsics.aliasEntry_sound_of_check wraps aliasCheck eval
              simp only [pass, Bool.false_eq_true, ite_false, tgt] at inner
              have checkedFn (f : Lower.Fn) (hf : f ∈ [ParamsEntry.checkU32Fn, byteConverter d, readSlot,
                  bridge .envelope d root, wrapper .envelope i]) : World.checkFunction s f = true :=
                List.all_eq_true.mp generated f (by simpa [functions, tail] using hf)
              have field := TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
              have kernel' := KernelPrimContracts.ofCheckGoldilocks kernel
              have io' := ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check blake) io
              obtain ⟨bs, raw, readHeap, read, ext1, stream, call⟩ :=
                readEnvelopeAssert field io' stark (checkedFn _ (by simp)) (checkedFn _ (by simp)) (checkedFn _ (by simp)) inner
              have helper := localName_of_noColon' (streamToDataByteListName d.core.bytes) (by
                simp [streamToDataByteListName, String.toList_append, listName])
              obtain ⟨sd, cd, blob, mid, ext2, hd, hc, input, ord, selected⟩ :=
                envelope_bridge_plain d root tail head (localName_of_noColon' _ digestName)
                  (localName_of_noColon' _ listName) helper field kernel' io' (checkedFn _ (by simp))
                  (checkedFn _ (by simp)) (checkedFn _ (by simp)) stream call
              obtain ⟨value, blobShape⟩ := RecursiveFirInput.inputBytes_sound shape input
              obtain ⟨ns, pubA, dsRep, sa⟩ := RecursiveFirInput.inputDigest_sound dig hd
              obtain ⟨nc, pubB, dcRep, sc⟩ := RecursiveFirInput.inputDigest_sound dig hc
              refine ⟨root, fd, _, [sd, cd, blob], mid, rfl, hf, size, ret,
                ⟨d, slot, bytes, ns, nc, bs, hl, hs, ext1.trans ext2, pubA, pubB, rfl⟩,
                ?_, ?_, selected, plainRootArgsOk hl plainSpine hd hc ord⟩
              · rw [reps]
                exact .cons dsRep (.cons dcRep (.cons value .nil))
              · rw [shapes]
                exact .cons sa (.cons sc (.cons blobShape .nil))
    · cases hex : P.exports[i]? with
      | none => simp [directEnvelopeOk, hex] at hd
      | some root0 =>
        simp only [directEnvelopeOk, hex, Bool.and_eq_true] at hd
        obtain ⟨hlayOk, hdir⟩ := hd
        cases hlayA : layoutFor program root0 Entry.envelope.slots.length with
        | error _ => simp [hlayA, Except.isOk, Except.toBool] at hlayOk
        | ok d =>
          obtain ⟨root, fd, dCore, slot, bl, ns, nc, bss, args, mid, hexp, hfun, hsize, hret,
            hlayR, hres, ext, hlen, _, pubA, pubC, reps, vals, call, rok⟩ :=
            DirectEntryOrd.directEntryOk_goldilocks hdir kernel blake io ev
          rw [hex] at hexp; cases hexp
          have hcore : d.core = dCore := layoutFor_core_eq hlayA hlayR
          rcases bss with _ | ⟨bs, _ | _⟩ <;> simp [Entry.toDirect, Entry.slots] at hlen
          exact ⟨root0, fd, _, args, mid, rfl, hfun, hsize, hret,
            ⟨d, slot, bl, ns, nc, bs, hlayA, hcore ▸ hres, ext, pubA, pubC, rfl⟩,
            reps, vals, call, rok⟩
}

/-- info: 'IxCC.AiurBackend.AggrStreamABI.envelopeAbi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms envelopeAbi

def aggrSplitObs (_world : World Driver.F) (P : Fir.Program) (cert : ShapeCert)
    (program : Generic.Program Nat) (root : Fir.FunId)
    (allowed claim : SourceValue Driver.F) (h mid : Heap Driver.F) (vals : List Fir.Val) : Prop :=
  ∃ (d : RecursiveEntry.Layout) (slot : RecursiveFirInput.CtorSlot)
    (b : RecursiveFirInput.BytesLayout) (ns nc : List Nat)
    (env k0 c0 p0 k1 c1 p1 : List UInt8),
    RecursiveEntry.layoutFor program root Entry.envelopeSplit.slots.length = .ok d ∧
    RecursiveFirInput.resolveLayouts P cert root d = some (slot, b) ∧
    Heap.Extends h mid ∧
    env.length < 2 ^ 32 ∧ k0.length < 2 ^ 32 ∧ c0.length < 2 ^ 32 ∧ p0.length < 2 ^ 32 ∧
    k1.length < 2 ^ 32 ∧ c1.length < 2 ^ 32 ∧ p1.length < 2 ^ 32 ∧
    RecursiveFirInput.PublicWords allowed ns ∧ RecursiveFirInput.PublicWords claim nc ∧
    vals = DirectFirInput.encodeArgs P slot b ns nc [env, k0, c0, p0, k1, c1, p1]

def aggrSplitSrcCheck (front : Recheck.FrontFir) (P : Fir.Program) (cert : ShapeCert)
    (program : Generic.Program Nat) (root : Fir.FunId)
    (ctors : RecursiveFirInput.SourceCtors) : Bool :=
  match RecursiveEntry.layoutFor program root Entry.envelopeSplit.slots.length with
  | .error _ => false
  | .ok d =>
    match RecursiveFirInput.resolveLayouts P cert root d with
    | none => false
    | some (slot, b) => RecursiveFirInput.sourceLayoutOk front P slot b ctors

def envelopeSplitAbi : EntryAbi where
  entry := Entry.envelopeSplit.publicName
  arity := 9
  check P cert plan i program s spec :=
    DirectEntryOrd.directEntryOk P cert plan i program s spec
      Entry.envelopeSplit.toDirect Entry.envelopeSplit.publicName
  Obs := aggrSplitObs
  sound := by
    intro P cert plan i program s spec a b h h' checked kernel blake io ev
    obtain ⟨root, fd, d, slot, bl, ns, nc, bss, args, mid, hexp, hfun, hsize, hret,
      hlay, hres, ext, hlen, hbounds, pubA, pubC, reps, vals, call, rok⟩ :=
      DirectEntryOrd.directEntryOk_goldilocks checked kernel blake io ev
    rcases bss with _ | ⟨env, _ | ⟨k0, _ | ⟨c0, _ | ⟨p0, _ | ⟨k1, _ | ⟨c1, _ | ⟨p1, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [Entry.toDirect, Entry.slots] at hlen
    exact ⟨root, fd, _, args, mid, hexp, hfun, hsize, hret,
      ⟨d, slot, bl, ns, nc, env, k0, c0, p0, k1, c1, p1, hlay, hres, ext,
       hbounds env (by simp), hbounds k0 (by simp), hbounds c0 (by simp), hbounds p0 (by simp),
       hbounds k1 (by simp), hbounds c1 (by simp), hbounds p1 (by simp), pubA, pubC, rfl⟩,
      reps, vals, call, rok⟩
  obsLength := by
    rintro world P cert program root a b h mid vals
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    rfl
  SrcWit := RecursiveFirInput.SourceCtors
  srcCheck := aggrSplitSrcCheck
  srcAligned := by
    rintro world front P cert program root w a b h mid vals ok
      ⟨d, slot, bl, ns, nc, env, k0, c0, p0, k1, c1, p1, hlay, hres, _, _, _, _, _, _, _, _,
       pubA, pubC, rfl⟩
    simp only [aggrSplitSrcCheck, hlay, hres, RecursiveFirInput.sourceLayoutOk,
      Bool.and_eq_true] at ok
    obtain ⟨⟨dm, nm⟩, cm⟩ := ok
    exact ⟨_, .cons (digest_aligned dm (publicWords_length pubA))
      (.cons (digest_aligned dm (publicWords_length pubC))
        (.cons (bytes_aligned nm cm env)
          (.cons (bytes_aligned nm cm k0)
            (.cons (bytes_aligned nm cm c0)
              (.cons (bytes_aligned nm cm p0)
                (.cons (bytes_aligned nm cm k1)
                  (.cons (bytes_aligned nm cm c1)
                    (.cons (bytes_aligned nm cm p1) (.nil front)))))))))⟩

/-- info: 'IxCC.AiurBackend.AggrStreamABI.envelopeSplitAbi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms envelopeSplitAbi

end IxCC.AiurBackend.AggrStreamABI

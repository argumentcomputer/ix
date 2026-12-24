import IxCCAiur.AggrEnvelopeEntrySound
import IxCCAiur.BigNatBindingContracts
import IxCCAiur.RecursiveFirLayout

/-! # FIR representation of the bytes passed to the aggregation envelope root -/

set_option autoImplicit false

namespace IxCC.AiurBackend.AggrStreamABI

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StructuredEntry (ByteListLayout encodeBytes ctorInfoAt)
open WitnessIO (DataByteListDesc ObjSpineBytes TailObjBytes)
open BigNatLower (BigNatPlan BigRep FastRepEnv)
open BigNatWholeProof (BVR BTVR bigDataFieldRep bigDataFieldNeedsPtr)
open Lower (natLimit ctorNameOf objQName bytesQName)
open TypedRep (dataName dataQName)
open IxCC.Fir (Program)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Shape (Shape DataDecl)
open IxCC.Key (CtorKey)

variable {F : Type} [Field F]

/-- These names and constructor indices are taken from the typed compiler's byte list. -/
def byteDesc (l : ByteListLayout) : DataByteListDesc := ⟨dataName l.dataId, l.nilCtor, l.consCtor⟩

private theorem objSpine_bvr {P : Program} {l : ByteListLayout} {h : Heap F}
    {nilEntry consEntry : Lam.CtorInfo}
    (nilAt : P.ctors[l.idxNil]? = some nilEntry) (nilArity : nilEntry.arity = 0)
    (nilName : ctorNameOf l.idxNil nilEntry.key = l.nilCtor)
    (consAt : P.ctors[l.idxCons]? = some consEntry) (consArity : consEntry.arity = 2)
    (consName : ctorNameOf l.idxCons consEntry.key = l.consCtor)
    {bs : List UInt8} {v : SourceValue F} (bytes : ObjSpineBytes (byteDesc l) h bs v) :
    BVR P objQName bytesQName h (encodeBytes P l bs) v := by
  have nkey : (ctorInfoAt P l.idxNil).key = nilEntry.key := by simp [ctorInfoAt, nilAt]
  have ckey : (ctorInfoAt P l.idxCons).key = consEntry.key := by simp [ctorInfoAt, consAt]
  induction bytes with
  | nil =>
    change BVR P _ _ h (.ctor (ctorInfoAt P l.idxNil) []) (.construct objQName l.nilCtor [])
    rw [← nilName, ← nkey]
    exact .ctor nilAt nkey.symm (by simp [nilArity]) .nil
  | @cons b bs ba ta rest byteCell tailCell tail ih =>
    change BVR P _ _ h (.ctor (ctorInfoAt P l.idxCons) [.lit (.nat b.toNat), encodeBytes P l bs])
      (.construct objQName l.consCtor [.ptr (.enum objQName) ba, .ptr (.enum objQName) ta])
    rw [← consName, ← ckey]
    exact .ctor consAt ckey.symm (by simp [consArity])
      (.cons byteCell (.nat (lt_trans b.toNat_lt (by decide))) (.cons tailCell ih .nil))

private def acceptsInputShape (base : Shape) : Shape → Bool
  | .inter a b => acceptsInputShape base a && acceptsInputShape base b
  | sh => base.le sh

private theorem acceptsInputShape_sound {cert : ShapeCert} {enc : Fir.Shape.ArrEnc}
    {v : Fir.Val} {base : Shape} (value : Fir.Shape.ValOk cert enc base v) :
    ∀ {sh}, acceptsInputShape base sh = true → Fir.Shape.ValOk cert enc sh v
  | .inter _ _, ok =>
    let h := Bool.and_eq_true_iff.mp ok
    .inter (acceptsInputShape_sound value h.1) (acceptsInputShape_sound value h.2)
  | .any, ok | .nat, ok | .natLt _, ok | .word _, ok | .irr, ok | .enum _, ok
  | .data _, ok | .fn _ _, ok | .arr _ _, ok => Fir.Proof.Shape.leSound _ _ _ _ _ ok value

private def headRepOk : Bool → BigRep → Bool
  | true, .base .obj => true
  | false, .base .w8 | false, .base .w16 => true
  | false, .base (.nat k) => decide (256 ≤ k)
  | _, _ => false

private theorem headRep_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {owner : Nat} (b : UInt8) (boxed : Bool) (r : BigRep)
    (ok : headRepOk boxed r = true) : bigDataFieldNeedsPtr fast owner r = false ∧
      BTVR P cert plan fast h r (.lit (.nat b.toNat)) (WitnessIO.firstByte boxed b) := by
  have byte := b.toNat_lt
  have small : b.toNat < natLimit := lt_of_lt_of_le byte (by decide)
  cases boxed <;> cases r with
  | bigNat => contradiction
  | base base =>
    cases base <;> first
    | contradiction
    | exact ⟨rfl, .obj (.nat small)⟩
    | exact ⟨rfl, .w8 byte⟩
    | exact ⟨rfl, .w16 (lt_of_lt_of_le byte (by decide))⟩
    | exact ⟨rfl, .nat (lt_min (lt_of_lt_of_le byte (of_decide_eq_true ok)) small)⟩

/-- Check the constructor slots, field representations, and unboxed outer data
node used by the compiler. The cons tail stores the remaining list as an object. -/
def boxedFirBytesOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (l : ByteListLayout) (nilCase consCase : Nat) (boxed : Bool) : Bool :=
  match P.ctors[l.idxNil]?, P.ctors[l.idxCons]?, cert.data? l.dataId with
  | some n, some c, some data =>
    match data.ctors[nilCase]?, data.ctors[consCase]? with
    | some (kn, []), some (kc, [head, tail]) => decide (
        n.arity = 0 ∧ c.arity = 2 ∧ ctorNameOf l.idxNil n.key = l.nilCtor ∧
        ctorNameOf l.idxCons c.key = l.consCtor ∧ kn = n.key ∧ kc = c.key ∧
        fast.isPtrData l.dataId = false ∧
        acceptsInputShape (.natLt 256) head = true ∧ acceptsInputShape (.data l.dataId) tail = true ∧
        headRepOk boxed (bigDataFieldRep plan fast l.dataId consCase 0 head) = true ∧
        bigDataFieldRep plan fast l.dataId consCase 1 tail = .base .obj)
    | _, _ => false
  | _, _, _ => false

/-- The typed outer byte list and its object tail represent the canonical FIR constructors
for the bytes supplied by the reader, with the shapes declared in the FIR certificate. -/
theorem tailObjBytes_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {l : ByteListLayout} {nilCase consCase : Nat} {boxed : Bool} {enc : Fir.Shape.ArrEnc}
    (ok : boxedFirBytesOk P cert plan fast l nilCase consCase boxed = true)
    {h : Heap F} {bs : List UInt8} {v : SourceValue F} (rep : TailObjBytes (byteDesc l) boxed h bs v) :
    BTVR P cert plan fast h (.base (.data l.dataId)) (encodeBytes P l bs) v ∧
    Fir.Shape.ValOk cert enc (.data l.dataId) (encodeBytes P l bs) := by
  unfold boxedFirBytesOk at ok
  split at ok <;> try contradiction
  rename_i n c data atNil atCons atData
  split at ok <;> try contradiction
  rename_i nk ck head tail hnil hcons
  obtain ⟨na, ca, nn, cn, rfl, rfl, noPtr, headOk, tailOk, headRep, tailObj⟩ := of_decide_eq_true ok
  have nkey : (ctorInfoAt P l.idxNil).key = n.key := by simp [ctorInfoAt, atNil]
  have ckey : (ctorInfoAt P l.idxCons).key = c.key := by simp [ctorInfoAt, atCons]
  have valid : Fir.Shape.ValOk cert enc (.data l.dataId) (encodeBytes P l bs) := by
    clear rep
    induction bs with
    | nil =>
      exact .data atData (nkey.symm ▸ List.mem_of_getElem? hnil) .nil
    | cons b bs ih =>
      exact .data atData (ckey.symm ▸ List.mem_of_getElem? hcons)
        (.cons (acceptsInputShape_sound (.natLt b.toNat_lt) headOk)
          (.cons (acceptsInputShape_sound ih tailOk) .nil))
  refine ⟨?_, valid⟩
  cases rep with
  | nil =>
    change BTVR P cert plan fast h (.base (.data l.dataId)) (.ctor (ctorInfoAt P l.idxNil) [])
      (.construct (dataQName l.dataId) l.nilCtor [])
    rw [← nn, ← nkey]
    exact .dataVal noPtr atData (nkey.symm ▸ hnil) atNil nkey.symm (by simp [na]) (by simp [na]) .nil
  | @cons b bs rest spine =>
    change BTVR P cert plan fast h (.base (.data l.dataId))
      (.ctor (ctorInfoAt P l.idxCons) [.lit (.nat b.toNat), encodeBytes P l bs])
      (.construct (dataQName l.dataId) l.consCtor
        [WitnessIO.firstByte boxed b, rest])
    rw [← cn, ← ckey]
    refine .dataVal noPtr atData (ckey.symm ▸ hcons) atCons ckey.symm (by simp [ca]) (by simp [ca]) ?_
    obtain ⟨headIn, headValue⟩ := headRep_sound (P := P) (cert := cert) (plan := plan) (fast := fast)
      (h := h) (owner := l.dataId) b boxed _ headRep
    refine .consInline headIn headValue (.consInline (by rw [tailObj]; rfl) ?_ .nil)
    rw [tailObj]
    exact .obj (objSpine_bvr atNil na nn atCons ca cn spine)


/-- The private stream read by the public aggregator enters its selected function as
the FIR byte list at the checked layout. The heap and the returned decision match the call. -/
theorem EnvelopeAcceptedCall.firBytes [DecidableEq F] {world : World F} {d : Layout} {root : Fir.FunId}
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {l : ByteListLayout} {nilCase consCase : Nat} {enc : Fir.Shape.ArrEnc}
    (desc : d.core.bytes = byteDesc l)
    (ok : boxedFirBytesOk P cert plan fast l nilCase consCase d.boxedBytes = true)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (run : EnvelopeAcceptedCall world d root allowed claim h h') :
    ∃ (bs : List UInt8) (raw sd cd blob : SourceValue F) (readHeap mid : Heap F),
      EvalFn world (Lower.qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧ Heap.Extends readHeap mid ∧
      RecursiveEntry.InputDigest d.core mid allowed sd ∧ RecursiveEntry.InputDigest d.core mid claim cd ∧
      BTVR P cert plan fast mid (.base (.data l.dataId)) (encodeBytes P l bs) blob ∧
      Fir.Shape.ValOk cert enc (.data l.dataId) (encodeBytes P l bs) ∧
      EvalFn world (Lower.qualified (Lower.funName root)) [sd, cd, blob] mid (.field 1) h' := by
  obtain ⟨_, bs, raw, sd, cd, blob, readHeap, mid, read, ext1, stream, ext2, hd, hc, input, call⟩ := run
  obtain ⟨value, shape⟩ := tailObjBytes_btvr (enc := enc) ok (desc ▸ input)
  exact ⟨bs, raw, sd, cd, blob, readHeap, mid, read, ext1, stream, ext2, hd, hc, value, shape, call⟩

/-- info: 'IxCC.AiurBackend.AggrStreamABI.EnvelopeAcceptedCall.firBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnvelopeAcceptedCall.firBytes


open RecursiveFirInput (CtorSlot BytesLayout encodeDigest PublicWords)
open BigNatWholeProof (bigFast paramBigReps BTVRs)
open IxCC.Fir.Shape (ValsOk)
open TypedBackward (dummyEnc)

private def argReps (digest : CtorSlot) (bytes : ByteListLayout) : List BigRep :=
  [.base (.data digest.dataId), .base (.data digest.dataId), .base (.data bytes.dataId)]

private def argShapes (digest : CtorSlot) (bytes : ByteListLayout) : List Shape :=
  [.data digest.dataId, .data digest.dataId, .data bytes.dataId]

/-- The public export and the structured function agree on the three parameter
representations, the digest record constructor, and the boxed-tail byte-list encoding. -/
def envelopeFirInputsOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (entry root : Nat) (d : Layout) (digest : CtorSlot) (b : BytesLayout)
    (exports : List Fir.FunId := P.exports) : Bool :=
  let fast := bigFast P cert
  match P.fun? root with
  | none => false
  | some fd =>
    decide (exports[entry]? = some root ∧ d.core.bytes = byteDesc b.list ∧
      paramBigReps cert plan fast root fd = argReps digest b.list ∧
      (cert.fn root).params = argShapes digest b.list) &&
    RecursiveFirInput.digestOk P cert plan fast d.core digest &&
    boxedFirBytesOk P cert plan fast b.list b.nilCase b.consCase d.boxedBytes

def encodeEnvelopeArgs (P : Program) (digest : CtorSlot) (b : BytesLayout)
    (allowed claim : List Nat) (blob : List UInt8) : List Fir.Val :=
  [encodeDigest P digest allowed, encodeDigest P digest claim, encodeBytes P b.list blob]

/-- The checked public call reaches the selected root on the FIR encodings of the two
public digests and the private byte stream. All three arguments have their certified shapes. -/
def EnvelopeFirCall [DecidableEq F] (world : World F) (P : Program) (cert : ShapeCert)
    (plan : BigNatPlan) (i root : Nat) (digest : CtorSlot) (b : BytesLayout)
    (allowed claim : SourceValue F) (h h' : Heap F) (exports : List Fir.FunId := P.exports) : Prop :=
  ∃ (fd : Fir.Fun) (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue F)
    (args : List (SourceValue F)) (readHeap mid : Heap F),
    P.fun? root = some fd ∧ exports[i]? = some root ∧
    EvalFn world (Lower.qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
    Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧ Heap.Extends readHeap mid ∧
    PublicWords allowed ns ∧ PublicWords claim nc ∧
    BTVRs P cert plan (bigFast P cert) mid (paramBigReps cert plan (bigFast P cert) root fd)
      (encodeEnvelopeArgs P digest b ns nc bs) args ∧
    ValsOk cert dummyEnc (cert.fn root).params (encodeEnvelopeArgs P digest b ns nc bs) ∧
    EvalFn world (Lower.qualified (Lower.funName root)) args mid (.field 1) h'

theorem EnvelopeAcceptedCall.firInputs [DecidableEq F] {world : World F} {d : Layout} {i root : Nat}
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {digest : CtorSlot} {b : BytesLayout}
    {exports : List Fir.FunId} (inputs : envelopeFirInputsOk P cert plan i root d digest b exports = true)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (run : EnvelopeAcceptedCall world d root allowed claim h h') :
    EnvelopeFirCall world P cert plan i root digest b allowed claim h h' exports := by
  cases selected : P.fun? root with
  | none => simp [envelopeFirInputsOk, selected] at inputs
  | some fd =>
    simp only [envelopeFirInputsOk, selected, Bool.and_eq_true, decide_eq_true_eq] at inputs
    obtain ⟨⟨⟨exported, desc, reps, shapes⟩, dig⟩, lists⟩ := inputs
    obtain ⟨bs, raw, sd, cd, blob, readHeap, mid, read, ext1, stream, ext2, hd, hc, value, shape, call⟩ :=
      run.firBytes (enc := dummyEnc) desc lists
    obtain ⟨ns, ps, ds, vs⟩ := RecursiveFirInput.inputDigest_sound dig hd
    obtain ⟨nc, pc, dc, vc⟩ := RecursiveFirInput.inputDigest_sound dig hc
    refine ⟨fd, ns, nc, bs, raw, [sd, cd, blob], readHeap, mid, selected, exported,
      read, ext1, stream, ext2, ps, pc, ?_, ?_, call⟩
    · rw [reps]
      exact .cons ds (.cons dc (.cons value .nil))
    · rw [shapes]
      exact .cons vs (.cons vc (.cons shape .nil))

theorem envelope_alias_calls_fir_inputs [DecidableEq F]
    {program : Generic.Program Nat} {s : Generic.Source F} {d : Layout} {root i : Nat}
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {digest : CtorSlot} {b : BytesLayout}
    (checks : CheckedEnvelopeIngress program s d root i)
    (inputs : envelopeFirInputsOk P cert plan i root d digest b = true)
    (field : Gadgets.FieldCompatible F) (ops : KernelPrimSpec.KernelPrimContracts s.world)
    (io : WitnessIO.IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = Entry.envelope.publicName)
    (target : spec.targetEntry = Lower.qualified (Lower.entryName i)) (pass : spec.assertOk = false)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    EnvelopeFirCall s.world P cert plan i root digest b allowed claim h h' :=
  (envelope_alias_calls_selected checks field ops io wrapped aliasChecked publicName target pass ev).firInputs inputs

/-- info: 'IxCC.AiurBackend.AggrStreamABI.envelope_alias_calls_fir_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms envelope_alias_calls_fir_inputs


/-- Determine constructor slots from the two checked FIR parameter types and require
their representations to agree with the prepared aggregator's input layout. -/
def resolvedEnvelopeInputsOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (entry root : Nat) (d : Layout) : Bool :=
  (RecursiveFirInput.resolveLayouts P cert root d.core).any fun (digest, bytes) =>
    envelopeFirInputsOk P cert plan entry root d digest bytes

theorem EnvelopeAcceptedCall.resolvedFirInputs [DecidableEq F] {world : World F} {d : Layout} {i root : Nat}
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (inputs : resolvedEnvelopeInputsOk P cert plan i root d = true)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (run : EnvelopeAcceptedCall world d root allowed claim h h') :
    ∃ digest bytes, RecursiveFirInput.resolveLayouts P cert root d.core = some (digest, bytes) ∧
      EnvelopeFirCall world P cert plan i root digest bytes allowed claim h h' := by
  cases selected : RecursiveFirInput.resolveLayouts P cert root d.core with
  | none => simp [resolvedEnvelopeInputsOk, selected] at inputs
  | some slots =>
    obtain ⟨digest, bytes⟩ := slots
    exact ⟨digest, bytes, rfl, run.firInputs (by simpa [resolvedEnvelopeInputsOk, selected] using inputs)⟩

/-- info: 'IxCC.AiurBackend.AggrStreamABI.EnvelopeAcceptedCall.resolvedFirInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnvelopeAcceptedCall.resolvedFirInputs

end IxCC.AiurBackend.AggrStreamABI

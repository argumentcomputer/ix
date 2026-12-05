import IxCCAiur.Driver
import IxCCAiur.RecursiveFirPublic
import IxCCAiur.RecursiveFirFront
import IxCCAiur.AggrEnvelopeFirPublic
import IxCCAiur.BigNatAcceptedCall

/-! # Checked lowering of the unoptimized bodies of the two structured STARK entries -/

set_option autoImplicit false

namespace IxCC.AiurBackend.RawVerifierBody

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Driver (F)
open BigNatLower (BigNatPlan)
open RecursiveFirInput (SourceCtors CtorSlot BytesLayout PublicWords srcDigest srcBytes)

inductive Kind where
  | recursive
  | aggregation
  deriving Repr, DecidableEq

def Kind.publicName : Kind → String
  | .recursive => "MultiStark::verify_multi_stark_proof"
  | .aggregation => AggrStreamABI.Entry.envelope.publicName

def Kind.rootName : Kind → String
  | .recursive => "VerifierEntries.verifyRecursive"
  | .aggregation => "AggrEnvelope.verify"

def Kind.arity : Kind → Nat
  | .recursive => 5
  | .aggregation => 3

def Kind.inputCheck (kind : Kind) (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (plan : BigNatPlan) (i : Nat) (program : Generic.Program Nat) (s : Generic.Source F)
    (spec : CompressionIntrinsics.AliasSpec) : Bool :=
  match kind with
  | .recursive => RecursiveFirInput.publicEntryOk P cert plan i program s spec
  | .aggregation => AggrEnvelopeFirPublic.publicEntryOk P cert plan i program s spec

def layoutOf (kind : Kind) (p : Generic.Program Nat) (root : Nat) :
    Except String RecursiveEntry.Layout :=
  match kind with
  | .recursive => RecursiveEntry.layout p root
  | .aggregation =>
    return (← AggrStreamABI.layoutFor p root AggrStreamABI.Entry.envelope.slots.length).core

/-- A successful build retains the actual FIR recheck, the unmodified internal lowering
and its world checks. The root is selected in the source and FIR export tables. -/
structure Certificate (front : Driver.Front) (kind : Kind) (i : Nat) where
  levels : Recheck.FrontFir
  rechecked : Recheck.runFir front.cfg front.input.program front.cert = .ok levels
  address : Ixon.Address
  sourceId : Src.CId
  sourceRoot : levels.src.roots[i]? = some (address, sourceId)
  arity : Recheck.declaredParams levels.src sourceId = some kind.arity
  root : Fir.FunId
  exported : levels.fir.exports[i]? = some root
  sized : root < levels.fir.size
  shape : Fir.Shape.ShapeCert
  schedule : Schedule.CircuitSchedule
  body : TypedLower.LoweredProgram
  plan : BigNatPlan
  lowered : BigNatLower.lowerProgramWithBigNat (StructuredEntry.functionsOnly levels.fir) shape schedule =
    .ok (body, plan)
  nonempty : plan.isEmpty = false
  fragment : BigNatWholeProof.bigCoreProgram (StructuredEntry.functionsOnly levels.fir) shape plan = true
  returnNat : (BigNatWholeProof.retBigRep shape plan
    (BigNatWholeProof.bigFast (StructuredEntry.functionsOnly levels.fir) shape) root).isFieldNat = true
  layout : RecursiveEntry.Layout
  digest : CtorSlot
  bytes : BytesLayout
  ctors : SourceCtors
  resolved : RecursiveFirInput.resolveLayouts (StructuredEntry.functionsOnly levels.fir) shape root layout =
    some (digest, bytes)
  sourceLayout : RecursiveFirInput.sourceLayoutOk levels (StructuredEntry.functionsOnly levels.fir) digest bytes ctors = true
  linked : Driver.TypedLinked
  layoutEq : layoutOf kind linked.lowered.program root = .ok layout
  spec : CompressionIntrinsics.AliasSpec
  name : linked.entry = kind.publicName
  rawWorld : TypedWorld.checkTypedWorld linked.prepared.environment.source body = true
  kernel : KernelPrimSpec.checkKernelPrimWorld linked.prepared.environment.source = true
  blake : Blake3Spec.checkBlake3World linked.prepared.environment.source = true
  io : WitnessIO.checkIxvmIOFunctions linked.prepared.environment.source = true
  inputs : kind.inputCheck levels.fir shape plan i linked.lowered.program linked.prepared.environment.source spec = true

def build (front : Driver.Front) (kind : Kind) (i : Nat) (sched : Schedule.CircuitSchedule) :
    Except String (Certificate front kind i) :=
  match checked : Recheck.runFir front.cfg front.input.program front.cert with
  | .error _ => .error "structured body: FIR certificate replay failed"
  | .ok levels =>
    match srcRoot : levels.src.roots[i]? with
    | none => .error "structured body: source export missing"
    | some (addr, cid) => do
      let names ← Src.AutoHints.extractNamedMap front.input.env
      unless names[kind.rootName]? == some addr do
        throw "structured body: unexpected source root"
      if hArity : Recheck.declaredParams levels.src cid = some kind.arity then
        match exp : levels.fir.exports[i]? with
        | none => throw "structured body: FIR export missing"
        | some root =>
          if size : root < levels.fir.size then
            let (seed, _) ← match kind with
              | .recursive => RecursiveEntry.infer front.input.env levels.src levels.fir root
              | .aggregation => AggrStreamABI.infer .envelope front.input.env levels.src levels.fir root
            let (shape, _) := Driver.refineUnseenNatFields levels.src levels.fir seed
            let internal := StructuredEntry.functionsOnly levels.fir
            let schedule := Driver.resolveSchedule levels.src levels.fir sched
            match low : BigNatLower.lowerProgramWithBigNat internal shape schedule with
            | .error _ => throw "structured body: BigNat lowering failed"
            | .ok (raw, plan) =>
              if nonempty : plan.isEmpty = false then
                if frag : BigNatWholeProof.bigCoreProgram internal shape plan = true then
                  if ret : (BigNatWholeProof.retBigRep shape plan (BigNatWholeProof.bigFast internal shape) root).isFieldNat = true then
                    let code ← match kind with
                      | .recursive => RecursiveEntry.attach raw.program levels.fir i
                      | .aggregation => AggrStreamABI.attach .envelope raw.program levels.fir i
                    match hLay : layoutOf kind code root with
                    | .error _ => throw "structured body: entry layout inspection failed"
                    | .ok layout =>
                      match resolved : RecursiveFirInput.resolveLayouts internal shape root layout with
                      | none => throw "structured body: FIR constructor slots could not be resolved"
                      | some (digest, bytes) =>
                        match RecursiveFirInput.sourceCtors? front.input.env levels.src with
                        | none => throw "structured body: source constructors could not be resolved"
                        | some ctors =>
                          if sourceOk : RecursiveFirInput.sourceLayoutOk levels internal digest bytes ctors = true then
                            let body := { raw with program := code }
                            let spec ← CompressionIntrinsics.aliasEntry code i (some kind.publicName) false
                            let program := Driver.linkedProgramWithAllPrims F
                              { linkBlake3 := true, witnessIO := true, aliasSpec? := some spec } body
                            let prepared ← Modules.prepare program [kind.publicName]
                            let world := prepared.environment.source
                            if checks : TypedWorld.checkTypedWorld world raw && KernelPrimSpec.checkKernelPrimWorld world &&
                                Blake3Spec.checkBlake3World world && WitnessIO.checkIxvmIOFunctions world &&
                                kind.inputCheck levels.fir shape plan i code world spec then
                              let linked : Driver.TypedLinked := {
                                lowered := body, shapeAccepted := true, program, entry := kind.publicName, exportRep := .irr
                                prepared, aliasSpec? := some spec, bigNatPlan := plan, firWork := levels.fir }
                              have hsplit : (((TypedWorld.checkTypedWorld world raw = true ∧
                                  KernelPrimSpec.checkKernelPrimWorld world = true) ∧
                                  Blake3Spec.checkBlake3World world = true) ∧
                                  WitnessIO.checkIxvmIOFunctions world = true) ∧
                                  kind.inputCheck levels.fir shape plan i code world spec = true := by
                                simpa only [Bool.and_eq_true] using checks
                              return Certificate.mk levels checked addr cid srcRoot hArity root exp size shape
                                schedule raw plan low nonempty frag ret layout digest bytes ctors
                                resolved sourceOk linked hLay spec rfl
                                hsplit.1.1.1.1 hsplit.1.1.1.2 hsplit.1.1.2 hsplit.1.2 hsplit.2
                            else throw s!"structured body: world checks failed (typed={TypedWorld.checkTypedWorld world raw}, kernel={KernelPrimSpec.checkKernelPrimWorld world}, blake3={Blake3Spec.checkBlake3World world}, io={WitnessIO.checkIxvmIOFunctions world}, inputs={kind.inputCheck levels.fir shape plan i code world spec})"
                          else throw "structured body: source and FIR constructors disagree"
                  else throw "structured body: the verifier result is not a scalar natural"
                else throw "structured body: unsupported FIR instruction or representation"
              else throw "structured body: expected a nonempty limb plan"
          else throw "structured body: invalid FIR export index"
      else throw "structured body: source arity differs"

theorem Certificate.bigLoweredWorld {front : Driver.Front} {kind : Kind} {i : Nat}
    (c : Certificate front kind i) :
    BigNatWholeProof.BigLoweredWorld (StructuredEntry.functionsOnly c.levels.fir) c.shape c.schedule
      c.body c.plan c.linked.prepared.environment.source.world :=
  BigNatWholeProof.bigLoweredWorld_of_check TypedGadgets.fieldCompatible64_goldilocks
    c.lowered c.linked.prepared.environment.source c.rawWorld (fun _ => c.kernel)

private theorem publicWords_length {pub : SourceValue F} {ns : List Nat}
    (h : PublicWords pub ns) : ns.length = 8 := by
  have := h.length_eq
  simpa using this.symm

private theorem idFirChain (P : Fir.Program) (fuel : Nat) :
    FirPassCompose.FirChain P P P P P .leaf fuel (fun _ _ => false) #[] :=
  ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

/-- Any accepted call of the checked recursive verifier entry lowers to a terminating
FIR evaluation returning `1` on the encoded public digests and private byte streams. -/
theorem Certificate.recursive_fir_sound {front : Driver.Front} {i : Nat}
    (c : Certificate front .recursive i)
    {sys claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      "MultiStark::verify_multi_stark_proof" [sys, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (k cl p : List UInt8) (steps : Nat),
      PublicWords sys ns ∧ PublicWords claim nc ∧
      Fir.run (StructuredEntry.functionsOnly c.levels.fir) steps c.root
        (RecursiveFirInput.encodeArgs (StructuredEntry.functionsOnly c.levels.fir)
          c.digest c.bytes ns nc k cl p) = .ok (.lit (.nat 1)) := by
  obtain ⟨root, fd, lay, slot, b, ns, nc, k, cl, p, args, mid,
    hexp, hfun, hsize, hret, hlay, hres, _, _, _, _, pubS, pubC, reps, vals, call⟩ :=
    RecursiveFirInput.publicEntryOk_goldilocks c.inputs c.kernel c.blake c.io ev
  rw [c.exported] at hexp
  cases hexp
  have hlayEq : lay = c.layout := by
    have h1 := c.layoutEq
    simp only [layoutOf] at h1
    rw [hlay] at h1
    exact Except.ok.inj h1
  subst hlayEq
  rw [c.resolved] at hres
  cases hres
  obtain ⟨steps, hrun⟩ := BigNatWholeProof.run_one_of_call TypedGadgets.fieldCompatible64_goldilocks
    c.bigLoweredWorld c.nonempty c.fragment hfun hsize hret reps vals call
  exact ⟨ns, nc, k, cl, p, steps, pubS, pubC, hrun⟩

/-- Any accepted call of the checked recursive verifier entry lifts through FIR recheck
to an observation of `1` at the source root (or a stuck source run). -/
theorem Certificate.recursive_source_sound {front : Driver.Front} {i : Nat}
    (c : Certificate front .recursive i)
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    {sys claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      "MultiStark::verify_multi_stark_proof" [sys, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (k cl p : List UInt8),
      PublicWords sys ns ∧ PublicWords claim nc ∧
      let args := [srcDigest c.ctors ns, srcDigest c.ctors nc,
        srcBytes c.ctors k, srcBytes c.ctors cl, srcBytes c.ctors p]
      ((∃ k' v, Src.run c.levels.src k' c.sourceId args = .ok v ∧ c.levels.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run c.levels.src k' c.sourceId args = .stuck) := by
  obtain ⟨ns, nc, k, cl, p, steps, pubS, pubC, hrun⟩ := c.recursive_fir_sound ev
  refine ⟨ns, nc, k, cl, p, pubS, pubC, ?_⟩
  exact RecursiveFirInput.source_of_checked_fir_call c.rechecked
    (idFirChain c.levels.fir steps) c.sourceRoot c.exported rfl covered
    c.sourceLayout (publicWords_length pubS) (publicWords_length pubC) (Nat.le_refl steps) hrun

/-- Any accepted call of the checked aggregation envelope entry lowers to a terminating
FIR evaluation returning `1` on the encoded public digests and private envelope bytes. -/
theorem Certificate.aggregation_fir_sound {front : Driver.Front} {i : Nat}
    (c : Certificate front .aggregation i)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      AggrStreamABI.Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue F)
      (readHeap : Heap F) (steps : Nat),
      EvalFn c.linked.prepared.environment.source.world
        (Lower.qualified AggrStreamABI.readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      Fir.run (StructuredEntry.functionsOnly c.levels.fir) steps c.root
        (AggrStreamABI.encodeEnvelopeArgs (StructuredEntry.functionsOnly c.levels.fir)
          c.digest c.bytes ns nc bs) = .ok (.lit (.nat 1)) := by
  obtain ⟨root, fd, d, slot, b, ns, nc, bs, raw, args, readHeap, mid,
    hexp, hfun, hsize, hret, hlay, hres, read, ext1, stream, _, pubA, pubC, reps, vals, call⟩ :=
    AggrEnvelopeFirPublic.publicEntryOk_goldilocks c.inputs c.kernel c.blake c.io ev
  rw [c.exported] at hexp
  cases hexp
  have hcoreEq : d.core = c.layout := by
    have h1 := c.layoutEq
    simp only [layoutOf, bind, Except.bind, hlay, pure, Except.pure] at h1
    exact Except.ok.inj h1
  rw [hcoreEq, c.resolved] at hres
  cases hres
  obtain ⟨steps, hrun⟩ := BigNatWholeProof.run_one_of_call TypedGadgets.fieldCompatible64_goldilocks
    c.bigLoweredWorld c.nonempty c.fragment hfun hsize hret reps vals call
  exact ⟨ns, nc, bs, raw, readHeap, steps, read, ext1, stream, pubA, pubC, hrun⟩

/-- Any accepted call of the checked aggregation envelope entry lifts through FIR recheck
to an observation of `1` at the source root (or a stuck source run). -/
theorem Certificate.aggregation_source_sound {front : Driver.Front} {i : Nat}
    (c : Certificate front .aggregation i)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      AggrStreamABI.Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue F) (readHeap : Heap F),
      EvalFn c.linked.prepared.environment.source.world
        (Lower.qualified AggrStreamABI.readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      let args := [srcDigest c.ctors ns, srcDigest c.ctors nc, srcBytes c.ctors bs]
      ((∃ k' v, Src.run c.levels.src k' c.sourceId args = .ok v ∧ c.levels.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run c.levels.src k' c.sourceId args = .stuck) := by
  obtain ⟨ns, nc, bs, raw, readHeap, steps, read, ext1, stream, pubA, pubC, hrun⟩ :=
    c.aggregation_fir_sound ev
  refine ⟨ns, nc, bs, raw, readHeap, read, ext1, stream, pubA, pubC, ?_⟩
  exact AggrEnvelopeFirPublic.source_of_checked_fir_call c.rechecked
    (idFirChain c.levels.fir steps) c.sourceRoot c.exported rfl covered
    c.sourceLayout (publicWords_length pubA) (publicWords_length pubC) (Nat.le_refl steps) hrun

end IxCC.AiurBackend.RawVerifierBody

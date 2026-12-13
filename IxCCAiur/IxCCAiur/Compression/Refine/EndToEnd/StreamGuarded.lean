import IxCCAiur.Compression.Refine.EndToEnd.StreamBindings
import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarGuard

/-! The stream encoder receives a plain field. Its FIR caller supplies the
Unicode invariant. All other bindings retain their existing contracts. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Fir (Program FunId)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn funName qualified natLimit)
open TypedLower (LoweredProgram)
open BigNatLower (BigNatPlan)
open WitnessIO (DataByteListDesc)
open StreamElimStageB StreamElimStageBBridge StreamElimBridge CodecBytesBoundSound
open StructuredEntry (functionsOnly)
open Driver (TypedLinked Front)
open CertifiedBuild (CertifiedCutoverFusedStreamHyps)

variable {F : Type} [Field F] [DecidableEq F]


open IxCC.Fir (Fun CtorInfo Val)
open BigNatWholeProof (paramBigReps bigFast BTVRs retBigRep RelClockBound BTVR)
open BigNatLower (BigRep)
open CertifiedBindings23Concrete
open Gadgets (WorldHasFn)
open Backward (EvalFnN)
open private IxCC.AiurBackend.StreamBindings.member from
  IxCCAiur.Compression.Refine.EndToEnd.StreamBindings

/-- The unwrapped field, actual FIR body, and byte-stream layout. -/
inductive ScalarEncoder (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (w : World F) (g : FunId) : Prop where
  | mk {fd : Fun} {cpNm tlNm : String}
    {b : Nat} {rStream : BigRep}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = StreamStrings.encodeCode cCons cFalse cTrue)
    (sA : ByteStreamBigAdapter (F := F) P cert plan w rStream)
    (hsA : StreamStrings.Matches sA cNil cCons)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn w (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [.var cpNm, sA.unwrapExpr tlNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [.base (.nat b), rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream) : ScalarEncoder P cert plan w g

theorem ScalarEncoder.sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {w : World F} {g : FunId} {fd : Fun} {n slope slack : Nat}
    {vs : List Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (enc : ScalarEncoder P cert plan w g) (fc : Gadgets.FieldCompatible F)
    (kw : KernelPrimSpec.KernelPrimWorld w)
    (hf : P.fun? g = some fd)
    (args : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws)
    (ev : EvalFnN w n (qualified (funName g)) ws h r h') (valid : ScalarGuard.Allowed g g vs) :
    ∃ k v, RelClockBound (some (slope, slack)) (n + 1) k ∧ IxCC.Fir.evalCall P k g vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r := by
  cases enc with
  | mk hp har hfun hparams hbody sa hm hne hwf hparam hret =>
    rw [hparam fd hf] at args
    cases args with | cons first rest =>
    cases rest with | cons tail done =>
    cases done
    obtain ⟨cp, _, rfl, rfl⟩ := BigNatWholeProof.BTVR_nat_inv first
    obtain ⟨x, _, eq, hx⟩ := valid rfl
    cases eq
    have run := StreamStrings.encodeCaller fc kw sa hm hne hwf hret hp har hfun hparams hbody
      hx tail (by rw [Ix.Kernel.uint32_ofNat_toNat_of_valid hx]; exact ev)
    simp only [Ix.Kernel.uint32_ofNat_toNat_of_valid hx] at run
    exact ⟨1, _, Nat.mul_pos (Nat.succ_pos slope) (Nat.succ_pos n) |>.trans_le
      (Nat.le_add_right _ slack), run.1, run.2⟩

def GuardedImplementations (encoder : FunId) (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (skip : List String) (lp : LoweredProgram) (fns : List Fn)
    (d : DataByteListDesc) (ids : List FunId) (spec? : Option F13StageASpec)
    (codecs : List StageBSpec) : Prop :=
  encoder ∈ ids ∧ ∃ spec hashId, spec? = some spec ∧ hashId ∈ ids ∧ funName hashId = spec.fnName ∧
    ∃ hash : StreamHashWords.Binding P cert plan F d spec hashId,
    (∀ sp ∈ codecs, ∀ g ∈ ids, funName g = sp.fnName → Codec P cert plan F d g sp) ∧
    (∀ g ∈ ids, funName g ≠ spec.fnName → (∀ sp ∈ codecs, funName g ≠ sp.fnName) →
      (∃ f ∈ lp.program.functions, f.name = funName g) ∧
      (Core P cert plan (StreamHashCalls.ofBinding hash) (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) g ∨
        g = encoder ∧ ScalarEncoder P cert plan (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) g))


def ScalarHook (encoder : FunId) (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (w : World F) (ids : List FunId) (clock : Option (Nat × Nat)) (cap : Nat) : Prop :=
  ∀ g ∈ ids, ∀ fd, P.fun? g = some fd → g < P.size → ∀ n < cap, ∀ vs ws h r h',
    BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
    IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn g).params vs →
    EvalFnN w n (qualified (funName g)) ws h r h' → ScalarGuard.Allowed encoder g vs →
    ∃ k v, RelClockBound clock (n + 1) k ∧ IxCC.Fir.evalCall P k g vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r

theorem GuardedImplementations.sound {encoder : FunId}
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {skip : List String} {lp : LoweredProgram} {fns : List Fn}
    {d : DataByteListDesc} {ids : List FunId} {spec? : Option F13StageASpec}
    {codecs : List StageBSpec} {closed extSet sub : List String}
    {ret : List (String × RetSafety)} {slope slack cap : Nat}
    (impl : GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs)
    (fc : TypedGadgets.FieldCompatible64 F)
    (lib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hk : KernelPrimSpec.checkKernelPrimWorld s = true)
    (hb : BytesPrimSpec.checkBytesPrimWorld s = true)
    (h3 : Blake3Spec.checkBlake3World s = true)
    (stage : checkStreamElimStageABBridge s skip lp fns d
      (ids.map funName) closed extSet sub ret spec? codecs = true)
    (hs : 63 ≤ slope) (ht : 139 ≤ slack) (hc : cap ≤ natLimit) :
    ScalarHook encoder P cert plan
      (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
        lp d (ids.map funName) spec? codecs) ids (some (slope, slack)) cap := by
  obtain ⟨_, spec, hashId, rfl, _, hashName, hash, codec, core⟩ := impl
  have f := fc.toFieldCompatible
  have facts := stageABVirtualWorldFacts_of_check f stage lib (Blake3Spec.blake3LibraryWorld_of_check h3)
  have parts := stage
  unfold checkStreamElimStageABBridge at parts
  simp only [Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, closedOK⟩, special⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := parts

  intro g hg fd hf _ n hn vs ws h r h' args ok ev valid
  by_cases ha : funName g = spec.fnName
  · have eq := BigNatWholeProof.funName_inj_b (ha.trans hashName.symm)
    subst g
    obtain ⟨_, chip, run, _⟩ := hash.sound fc lib h3 stage ha hs (show 73 ≤ slack by omega) hc
    obtain ⟨v, hv, rep⟩ := chip fd hf n hn vs ws h r h' args ok ev
    obtain ⟨k, hk, hr⟩ := run n vs v hv
    exact ⟨k, v, hk, hr, rep⟩
  by_cases hb' : ∃ sp ∈ codecs, funName g = sp.fnName
  · obtain ⟨sp, mem, name⟩ := hb'
    obtain ⟨_, chip, run, red⟩ := (codec sp mem g hg name).sound
      (slope := slope) (slack := slack) (maxDepth := cap) f facts mem (by omega) (by omega)
    obtain ⟨v, hv, rep⟩ := chip fd hf n hn vs ws h r h' args ok (red n hn ws h r h' ev)
    obtain ⟨k, hk, hr⟩ := run n vs v hv
    exact ⟨k, v, hk, hr, rep⟩
  have hnsp : ∀ sp ∈ codecs, funName g ≠ sp.fnName := fun sp hsp he => hb' ⟨sp, hsp, he⟩
  obtain ⟨orig, body⟩ := core g hg ha hnsp
  have subG := IxCC.AiurBackend.StreamBindings.member special hg orig ha hnsp
  have opt := evalFnN_virtualOrigWorldAB_to_wOpt lib closedOK (Or.inr subG) ev
  have kw := kernelWorld (fns := fns) lib (KernelPrimSpec.kernelPrimWorld_of_check f hk)
  rcases body with body | ⟨rfl, enc⟩
  · have bp := bytesPrimContracts_unfusedWorldExcept (fnsRun := fns) lib
      (BytesPrimSpec.BytesPrimContracts.ofCheck f hb)
    obtain ⟨_, chip, run, _⟩ := body.sound (slope := slope) f kw bp ht hc
    obtain ⟨v, hv, rep⟩ := chip fd hf n hn vs ws h r h' args ok opt
    obtain ⟨k, hk, hr⟩ := run n vs v hv
    exact ⟨k, v, hk, hr, rep⟩
  · exact enc.sound f kw hf args opt valid

/-- Either every wrapper is total on its representation, or a checked FIR
invariant restricts the arguments reaching the plain-field UTF-8 wrapper. -/
def GuardedLinked (l : TypedLinked) : Prop :=
  Linked l ∨
  ∃ encoder cFalse cTrue, FirBoolPins (functionsOnly l.firWork) cFalse cTrue ∧
  ScalarGuard.checkProgram (functionsOnly l.firWork) encoder cTrue.key = true ∧
  BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions = true ∧
  ∀ lp run desc, l.loweredRaw? = some lp → l.loweredPreFuse? = some run →
    l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
    let w := computeStageABWitnesses l.prepared.environment.source lp run.program.functions
      desc.byteListDesc (l.boundFunIds.map funName)
    GuardedImplementations encoder (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source [l.entry] lp run.program.functions desc.byteListDesc
      l.boundFunIds w.2.2.2.2.1 w.2.2.2.2.2

theorem Linked.guarded {l : TypedLinked} (impl : Linked l) : GuardedLinked l := Or.inl impl

theorem GuardedLinked.sound {l : TypedLinked} {fuel idx slope slack cap : Nat}
    {front : Option Front} {fold : Bool}
    (impl : GuardedLinked l) (cut : CertifiedCutoverFusedStreamHyps l fuel idx front fold)
    (hs : 63 ≤ slope) (ht : 139 ≤ slack) (hc : cap ≤ natLimit) :
    ∀ lp run desc, l.loweredRaw? = some lp → l.loweredPreFuse? = some run →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := computeStageABWitnesses l.prepared.environment.source lp run.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      BigNatWholeProof.GuardedHookBelow (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
        (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
          l.prepared.environment.source.world run.program.functions)
          lp desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (slope, slack)) cap := by
  intro lp run desc raw pre params nonempty
  rcases impl with old | ⟨encoder, _, _, hp, guard, bytes, impl⟩
  · exact BigNatWholeProof.GuardedHookBelow.of_unrestricted
      (old.sound cut hs ht hc lp run desc raw pre params nonempty)
  obtain ⟨orig, preFuse, h1, h2, _, _, _, checks, _⟩ := cut.fusedStreamHyps
  cases Option.some.inj (h1.symm.trans raw)
  cases Option.some.inj (h2.symm.trans pre)
  obtain ⟨root, _, hroot, _⟩ := cut.rootInfo
  obtain ⟨entryAlias, eq, name, _⟩ := cut.aliasSelected
  have lib := cut.libNoProgExcept
  have stage := (checks desc params root hroot).2.2.2
  simp only [eq, name] at lib stage
  have bodies := impl _ _ desc raw pre params nonempty
  refine ⟨ScalarGuard.guard hp guard, ?_, ?_⟩
  · intro g hg vs
    exact fun eg => False.elim (hg (eg.symm ▸ bodies.1))
  exact bodies.sound TypedGadgets.fieldCompatible64_goldilocks
    lib (cut.kernelPrimWorld nonempty) (cut.bytesPrimWorld bytes) cut.blake3World stage hs ht hc

/-- info: 'IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ScalarEncoder.sound

/-- info: 'IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GuardedImplementations.sound

/-- info: 'IxCC.AiurBackend.StreamBindings.GuardedLinked.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GuardedLinked.sound

end IxCC.AiurBackend.StreamBindings

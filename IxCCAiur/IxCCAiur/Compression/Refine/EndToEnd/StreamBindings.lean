import IxCCAiur.Compression.Refine.EndToEnd.StreamCore
import IxCCAiur.Compression.Refine.EndToEnd.StreamCodec
import IxCCAiur.IxVM.CompiledDriverBridge

/-! # Deriving the fused stream hook from linked FIR implementations

The interface below uses the driver's own partition. It covers every bound
function, regardless of its position in the list. It is a sufficient criterion
for an artifact, not a proof that the shipped artifact satisfies the criterion.
-/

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

def Implementations (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (skip : List String) (lp : LoweredProgram) (fns : List Fn)
    (d : DataByteListDesc) (ids : List FunId) (spec? : Option F13StageASpec)
    (codecs : List StageBSpec) : Prop :=
  ∃ spec hashId, spec? = some spec ∧ hashId ∈ ids ∧ funName hashId = spec.fnName ∧
    ∃ hash : StreamHashWords.Binding P cert plan F d spec hashId,
    (∀ sp ∈ codecs, ∀ g ∈ ids, funName g = sp.fnName → Codec P cert plan F d g sp) ∧
    (∀ g ∈ ids, funName g ≠ spec.fnName → (∀ sp ∈ codecs, funName g ≠ sp.fnName) →
      (∃ f ∈ lp.program.functions, f.name = funName g) ∧
      Core P cert plan (StreamHashCalls.ofBinding hash) (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) g)

private theorem member {lp : LoweredProgram} {d : DataByteListDesc}
    {closed sub : List String} {ret : List (String × RetSafety)}
    {spec : F13StageASpec} {codecs : List StageBSpec} {ids : List FunId} {g : FunId}
    (check : checkBoundNonSpecialStageAB lp d closed (ids.map funName) sub ret (some spec) codecs = true)
    (mem : g ∈ ids) (orig : ∃ f ∈ lp.program.functions, f.name = funName g)
    (ha : funName g ≠ spec.fnName) (hb : ∀ sp ∈ codecs, funName g ≠ sp.fnName) :
    sub.contains (qualified (funName g)) = true := by
  obtain ⟨f, hf, he⟩ := orig
  have hm : (ids.map funName).contains (funName g) = true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, mem, rfl⟩)
  have hn : codecs.any (·.fnName == funName g) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨sp, hs, eq⟩ := List.any_eq_true.mp h
    exact hb sp hs (eq_of_beq eq).symm
  have h := List.all_eq_true.mp check f hf
  simp only [he, hm, beq_false_of_ne ha, hn, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Bool.and_eq_true] at h
  exact h.1.2

theorem Implementations.sound
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {skip : List String} {lp : LoweredProgram} {fns : List Fn}
    {d : DataByteListDesc} {ids : List FunId} {spec? : Option F13StageASpec}
    {codecs : List StageBSpec} {closed extSet sub : List String}
    {ret : List (String × RetSafety)} {slope slack cap : Nat}
    (impl : Implementations P cert plan s skip lp fns d ids spec? codecs)
    (fc : TypedGadgets.FieldCompatible64 F)
    (lib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hk : KernelPrimSpec.checkKernelPrimWorld s = true)
    (hb : BytesPrimSpec.checkBytesPrimWorld s = true)
    (h3 : Blake3Spec.checkBlake3World s = true)
    (stage : checkStreamElimStageABBridge s skip lp fns d
      (ids.map funName) closed extSet sub ret spec? codecs = true)
    (hs : 63 ≤ slope) (ht : 139 ≤ slack) (hc : cap ≤ natLimit) :
    BigBoundHookBelow P cert plan
      (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
        lp d (ids.map funName) spec? codecs) ids (some (slope, slack)) cap := by
  obtain ⟨spec, hashId, rfl, _, hashName, hash, codec, core⟩ := impl
  have f := fc.toFieldCompatible
  have facts := stageABVirtualWorldFacts_of_check f stage lib (Blake3Spec.blake3LibraryWorld_of_check h3)
  have parts := stage
  unfold checkStreamElimStageABBridge at parts
  simp only [Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, closedOK⟩, special⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := parts
  refine bigBoundHookBelow_virtualOrigWorldAB lib closedOK ?_ ?_ ?_
  · intro g hg ha hb'
    obtain ⟨orig, body⟩ := core g hg (ha spec rfl) hb'
    refine ⟨member special hg orig (ha spec rfl) hb', ?_⟩
    have kw := kernelWorld (fns := fns) lib (KernelPrimSpec.kernelPrimWorld_of_check f hk)
    have bp := bytesPrimContracts_unfusedWorldExcept (fnsRun := fns) lib
      (BytesPrimSpec.BytesPrimContracts.ofCheck f hb)
    obtain ⟨_, chip, run, _⟩ := body.sound (slope := slope) f kw bp ht hc
    intro fd hfun _ n hn vs ws h r h' args ok ev
    obtain ⟨v, hv, rep⟩ := chip fd hfun n hn vs ws h r h' args ok ev
    obtain ⟨k, hk, hr⟩ := run n vs v hv
    exact ⟨k, v, hk, hr, rep⟩
  · intro spec' he g _ name
    cases he
    have eq := BigNatWholeProof.funName_inj_b (name.trans hashName.symm)
    subst g
    obtain ⟨_, chip, run, _⟩ := hash.sound fc lib h3 stage name hs
      (show 73 ≤ slack by omega) hc
    intro fd hfun _ n hn vs ws h r h' args ok ev
    obtain ⟨v, hv, rep⟩ := chip fd hfun n hn vs ws h r h' args ok ev
    obtain ⟨k, hk, hr⟩ := run n vs v hv
    exact ⟨k, v, hk, hr, rep⟩
  · intro sp mem g hg name
    exact (codec sp mem g hg name).sound f facts mem (by omega) (by omega)

/-- Per-artifact code and layout evidence. The driver's checks select the
original and unfused programs, the byte-list descriptor and the partition. -/
def Linked (l : TypedLinked) : Prop :=
  BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions = true ∧
  ∀ lp run desc, l.loweredRaw? = some lp → l.loweredPreFuse? = some run →
    l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
    let w := computeStageABWitnesses l.prepared.environment.source lp run.program.functions
      desc.byteListDesc (l.boundFunIds.map funName)
    Implementations (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source [l.entry] lp run.program.functions desc.byteListDesc
      l.boundFunIds w.2.2.2.2.1 w.2.2.2.2.2

theorem Linked.sound {l : TypedLinked} {fuel idx slope slack cap : Nat}
    {front : Option Front} {fold : Bool}
    (impl : Linked l) (cut : CertifiedCutoverFusedStreamHyps l fuel idx front fold)
    (hs : 63 ≤ slope) (ht : 139 ≤ slack) (hc : cap ≤ natLimit) :
    ∀ lp run desc, l.loweredRaw? = some lp → l.loweredPreFuse? = some run →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := computeStageABWitnesses l.prepared.environment.source lp run.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      BigBoundHookBelow (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
        (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
          l.prepared.environment.source.world run.program.functions)
          lp desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (slope, slack)) cap := by
  intro lp run desc raw pre params nonempty
  obtain ⟨orig, preFuse, h1, h2, _, _, _, checks, _⟩ := cut.fusedStreamHyps
  cases Option.some.inj (h1.symm.trans raw)
  cases Option.some.inj (h2.symm.trans pre)
  obtain ⟨root, _, hroot, _⟩ := cut.rootInfo
  obtain ⟨entryAlias, eq, name, _⟩ := cut.aliasSelected
  have lib := cut.libNoProgExcept
  have stage := (checks desc params root hroot).2.2.2
  simp only [eq, name] at lib stage
  exact (impl.2 _ _ desc raw pre params nonempty).sound TypedGadgets.fieldCompatible64_goldilocks
    lib (cut.kernelPrimWorld nonempty) (cut.bytesPrimWorld impl.1) cut.blake3World stage hs ht hc

end IxCC.AiurBackend.StreamBindings

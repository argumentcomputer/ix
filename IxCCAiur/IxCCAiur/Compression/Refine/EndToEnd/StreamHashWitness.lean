import IxCCAiur.Compression.Refine.EndToEnd.StreamLayoutWitness
/-! # Evidence for an internal Stage A stream binding

The same FIR program supplies the implementation, input and output layouts and
BigNat slots. The binding itself is closed. The driver theorem is uniform in
the prepared environment because Stage A discovery consumes only the recorded
programs and descriptors. It claims neither acceptance of a full driver build
nor coverage of the current B2M16 production roster. -/

namespace Refine.EndToEnd.StreamBindingWitness
open IxCC.AiurBackend
open private Refine.EndToEnd.StreamBindingWitness.makeFun from IxCCAiur.Compression.Refine.EndToEnd.StreamBindingWitness
open BigNatWholeProof BigNatLower
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
theorem checkSlots : StreamHashWords.checkSlots linkageProgram cert plan 0 0 1 = true := by
  have hfun : linkageProgram.fun? 0 = some (Refine.EndToEnd.StreamBindingWitness.makeFun 0 [.obj] (StreamBlake.hashCode layout)) := by
    simp [linkageProgram, StructuredEntry.functionsOnly, program, IxCC.Fir.Program.fun?, IxCC.Src.NatMap.get?_insert]
  simp only [StreamHashWords.checkSlots, hfun, StreamBindings.checkBigSlotBridge,
    StreamBindings.checkDataIdsSlotClean, paramBigReps, BigNatWholeProof.retBigRep, bigDataFieldRep]
  have ef := fastFields
  generalize bigFast linkageProgram cert = fast at ef ⊢
  simp [cert, Refine.EndToEnd.StreamBindingWitness.makeFun, plan, IxCC.Fir.Shape.ShapeCert.fn, IxCC.Fir.Shape.ShapeCert.data?,
    IxCC.Fir.Shape.FunShapes.var, IxCC.Src.NatMap.getD, IxCC.Src.NatMap.get?_insert, FastRepEnv.repOf,
    BigNatPlan.isBigDataField, BigNatPlan.isBigVar,
    FastRepEnv.dataFieldNeedsPtr, FastRepEnv.isPtrData, ef.1, ef.2.1, ef.2.2]
  decide +kernel

theorem hashCheck :
    StreamHashWords.check linkageProgram cert plan bytes spec 0 candidate = true := by
  simp only [StreamHashWords.check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact ⟨rfl, rfl, rfl, by decide +kernel, checkInput, checkOutput, checkSlots, checkImpl⟩

def byteFn : Lower.Fn :=
  { name := "checkDigest"
    params := [("a", .array .field 8), ("b", .array .field 8)]
    result := .field
    body := .call "BytesPrim::digest_words_eq" (some []) [.var "a", .var "b"] }

def hashFn : Lower.Fn :=
  { name := Lower.funName 0
    params := [("xs", .named bytes.enumName [])]
    result := .named spec.dOut.enumName []
    body := .letValue (.bind "_b3_ws")
      (.call "Blake3::pack_digest" (some []) [.call "Blake3::hash" (some []) [.var "xs"]])
      (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws") }

def lowered : TypedLower.LoweredProgram :=
  { program := { functions := [hashFn, byteFn] }
    tier := .u64
    exportReps := [.data 1]
    demand := { needBytes := true }
    cert := cert }

theorem hashDiscovery :
    StreamElimBridge.discoverF13StageASpec? lowered lowered.program.functions bytes [Lower.funName 0]
      = some spec := by
  simp only [StreamElimBridge.discoverF13StageASpec?, lowered, hashFn, byteFn, spec, Lower.funName]
  decide +kernel

theorem codecs :
    StreamElimStageB.discoverStageBSpecs lowered lowered.program.functions bytes [Lower.funName 0]
      (some spec) = [] := by
  simp only [StreamElimStageB.discoverStageBSpecs, lowered, hashFn, byteFn, spec, Lower.funName]
  decide +kernel

theorem usesBytesPrim : BytesPrimLink.usesBytesPrimLibrary lowered.program.functions = true := by
  decide +kernel


theorem binding :
    Nonempty (StreamHashWords.Binding linkageProgram cert plan Driver.F bytes spec 0) :=
  (StreamHashWords.check_sound (F := Driver.F) hashCheck).2

theorem nonempty_hashBinding :
    Nonempty (plan.isEmpty = false ∧
      StreamHashWords.check linkageProgram cert plan bytes spec 0 candidate = true ∧
      Nonempty (StreamHashWords.Binding linkageProgram cert plan Driver.F bytes spec 0)) :=
  ⟨by simp [plan, BigNatPlan.isEmpty], hashCheck, binding⟩

/-- info: 'Refine.EndToEnd.StreamBindingWitness.nonempty_hashBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_hashBinding

theorem implementations (s : Aiur.Generic.Source Driver.F) (entry : String) :
    StreamBindings.Implementations linkageProgram cert plan s [entry] lowered
      lowered.program.functions bytes [0] (some spec) [] := by
  obtain ⟨b⟩ := binding
  refine ⟨spec, 0, rfl, by simp, rfl, b, ?_, ?_⟩
  · intro sp hs
    cases hs
  · intro g hg hn
    obtain rfl := List.mem_singleton.mp hg
    exact (hn rfl).elim

def params : ParamsEntry.ParamsDesc :=
  { (default : ParamsEntry.ParamsDesc) with
    bytes := ⟨0, 0, 1, bytes.nilCtor, bytes.consCtor⟩ }

def instantiate {p : Aiur.Modules.Program Driver.F} (prepared : Aiur.Modules.Prepared p) :
    Driver.TypedLinked :=
  { lowered, shapeAccepted := false
    program := p, entry := "Prog::checkDigest"
    exportRep := .nat 2, prepared := prepared
    bigNatPlan := plan, firWork := program, loweredRaw? := some lowered
    loweredPreFuse? := some lowered, boundFunIds := [0], paramsDesc? := some params }

theorem linked {p : Aiur.Modules.Program Driver.F} (prepared : Aiur.Modules.Prepared p) :
    StreamBindings.Linked (instantiate prepared) := by
  refine ⟨usesBytesPrim, ?_⟩
  intro lp run desc hl hr hd _
  change some lowered = some lp at hl
  change some lowered = some run at hr
  change some params = some desc at hd
  cases Option.some.inj hl
  cases Option.some.inj hr
  cases Option.some.inj hd
  let s := prepared.environment.source
  let w := StreamElimStageB.computeStageABWitnesses s lowered lowered.program.functions bytes [Lower.funName 0]
  change StreamBindings.Implementations linkageProgram cert plan s ["Prog::checkDigest"] lowered
    lowered.program.functions bytes [0] w.2.2.2.2.1 w.2.2.2.2.2
  simp only [w, StreamElimStageB.computeStageABWitnesses, hashDiscovery, codecs]
  exact implementations s _

theorem positiveLink {p : Aiur.Modules.Program Driver.F} (prepared : Aiur.Modules.Prepared p) :
    Nonempty (StreamBindings.Linked (instantiate prepared) ∧
      StreamBindings.GuardedLinked (instantiate prepared)) :=
  ⟨linked prepared, StreamBindings.Linked.guarded (linked prepared)⟩

/-- info: 'Refine.EndToEnd.StreamBindingWitness.positiveLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveLink
end Refine.EndToEnd.StreamBindingWitness

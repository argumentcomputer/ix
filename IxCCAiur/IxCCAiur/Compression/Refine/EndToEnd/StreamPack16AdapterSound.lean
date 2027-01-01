import IxCCAiur.Compression.Refine.EndToEnd.StreamPack16Sound
import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarSound
import IxCCAiur.Compression.Refine.EndToEnd.StreamBindingLookup

/-! # Packer execution before fusion

The operational relation uses the checked argument representations, the
actual function in the pre-fusion overlay and the same work FIR program.
The input, output, body and world checks are all executable. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.Pack16

open IxCC.Fir (Program FunId CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep)
open FrontendBindings (Pack16ModCand checkQuadU32_sound isByteOrNatRep_sound pack16ModBody)
open Lower (Fn qualified funName qualifyExprF)
open InlineFuseDriverBridge (unfusedWorldExcept checkLibNoProgCallsExcept)
open CodecBytesBoundSound (BigBoundSoundRelativeBelow)
open StreamElimStageBBridge (bytesPrimContracts_unfusedWorldExcept)
open private candidate from IxCCAiur.Compression.Refine.EndToEnd.StreamPack16Adapter

variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
  {fns : List Fn} {skip : List String} {s : Aiur.Generic.Source Driver.F}
  {g : FunId} {slope slack cap : Nat}

/-- Passing the gate on this wrapper supplies the relative execution
theorem including its bounded FIR clock. -/
theorem unfused (lib : checkLibNoProgCallsExcept skip s = true)
    (bp : BytesPrimSpec.checkBytesPrimWorld s = true)
    (ok : checkUnfused P cert plan fns g = true) (room : 1 ≤ slack) :
    BigBoundSoundRelativeBelow P cert plan (unfusedWorldExcept skip s.world fns)
      g (qualified (funName g)) slope slack cap := by
  simp only [checkUnfused, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨c, _, eq, check⟩ := ok
  subst g
  unfold checks at check
  split at check
  · rename_i fd wrapper hfd front
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq, and_true, and_assoc] at check
    obtain ⟨body, params, quad, names, unique, reps, valid, slots, args, out, ps, actual⟩ := check
    obtain ⟨entry, ⟨layout⟩⟩ := checkQuadU32_sound quad
    have fc := TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
    have hwrap : ScalarEncoder.checkFn fns (funName c.fid) c.pNames wrapper.body = true := by
      simp [ScalarEncoder.checkFn, front, ps]
    have hwf := ScalarEncoder.fn_of_check (skip := skip) (base := s.world) hwrap
    rw [actual] at hwf
    have harg : ∀ f, P.fun? c.fid = some f → funParamReps P cert c.fid f = c.rIns := by
      intro f hf
      cases Option.some.inj (hfd.symm.trans hf)
      exact args
    exact CodecBytesBoundSound.BigBoundSoundRelative.toBelow cap
      (CodecBytesBoundSound.bytesPrim_pack_16bytes_mod_bigBoundSoundRelative
        fc (bytesPrimContracts_unfusedWorldExcept (fnsRun := fns) lib
          (BytesPrimSpec.BytesPrimContracts.ofCheck fc bp))
        (bigSlotBridge_of_check slots) layout names ((Lower.allDistinct_iff_nodup _).mp unique)
        reps (fun r hr => isByteOrNatRep_sound (List.all_eq_true.mp valid r hr))
        hwf harg out (firOk (c := c) hfd params body room)
        (fun d _ _ _ _ ev => ⟨d, Nat.le_refl d, ev⟩))
  · contradiction

/-- info: 'IxCC.AiurBackend.StreamBindings.Pack16.unfused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unfused

open StreamElimBridge StreamElimStageB
open TypedLower (LoweredProgram)
open WitnessIO (DataByteListDesc)
open private InlineFuseNonVac.find?_qualified_eq_find?_name from IxCCAiur.InlineFuseDynamic

variable {raw : LoweredProgram} {d : DataByteListDesc}
  {ids : List FunId} {special : Option F13StageASpec}
  {codecs : List StageBSpec} {closed extSet sub : List String}
  {ret : List (String × RetSafety)}

private theorem arity (ok : checkUnfused P cert plan fns g = true) :
    ∃ f, fns.find? (·.name == funName g) = some f ∧ (f.params.map Prod.fst).length = 16 := by
  simp only [checkUnfused, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨c, _, eq, check⟩ := ok
  subst g
  unfold checks at check
  split at check
  · rename_i fd wrapper hfd front
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq, and_true, and_assoc] at check
    obtain ⟨_, _, _, names, _, _, _, _, _, _, ps, _⟩ := check
    rw [InlineFuseNonVac.find?_qualified_eq_find?_name] at front
    exact ⟨wrapper, front, by rw [ps, names]⟩
  · contradiction

private theorem noCodec {c : StageBSpec} (len : c.params.length = 16) :
    c.expectedRunBody = none := by
  have three : ∃ a b z xs, c.params = a :: b :: z :: xs := by
    match h : c.params with
    | a :: b :: z :: xs => exact ⟨a,b,z,xs,rfl⟩
    | [] | [_] | [_,_] => simp [h] at len
  obtain ⟨a,b,z,xs,eq⟩ := three
  unfold StageBSpec.expectedRunBody
  rw [eq]
  cases c.kind <;> first | rfl | (rename_i arg; cases arg <;> rfl)

/-- The packer cannot be replaced by the unary hash adapter or a one-
or two-input codec. Use the signature checked by the actual program. -/
private theorem preserved
    (stage : checkStreamElimStageABBridge s skip raw fns d
      (ids.map funName) closed extSet sub ret special codecs = true)
    (ok : checkUnfused P cert plan fns g = true)
    (member : g ∈ ids) (defined : ∃ fn' ∈ raw.program.functions, fn'.name = funName g) :
    checkProgSubClosedAB raw fns d (ids.map funName) special codecs sub = true ∧
    sub.contains (qualified (funName g)) = true := by
  obtain ⟨wrapper, find, len⟩ := arity ok
  unfold checkStreamElimStageABBridge at stage
  simp only [Bool.and_eq_true] at stage
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, closedOK⟩, other⟩, hash⟩, all⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := stage
  refine ⟨closedOK, ?_⟩
  have avoid : (match special with
      | some spec => funName g == spec.fnName
      | none => false) = false := by
    cases special with
    | none => rfl
    | some spec =>
      by_cases same : funName g = spec.fnName
      · simp only [checkF13StageA, Bool.and_eq_true] at hash
        have run := hash.1.2
        simp only [← same, find, Bool.and_eq_true, beq_iff_eq] at run
        rw [run.1] at len
        simp at len
      · exact beq_false_of_ne same
  have avoidB : codecs.any (·.fnName == funName g) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨spec, mem, beq⟩ := List.any_eq_true.mp h
    have same := eq_of_beq beq
    have good := List.all_eq_true.mp all spec mem
    simp only [checkStageBSpec, Bool.and_eq_true] at good
    have run := good.2
    rw [same, find] at run
    cases he : spec.expectedRunBody with
    | none => rw [he] at run; contradiction
    | some body =>
      simp only [he, Bool.and_eq_true, beq_iff_eq] at run
      rw [run.1] at len
      rw [noCodec len] at he
      contradiction
  obtain ⟨f, hf, name⟩ := defined
  have present : (ids.map funName).contains (funName g) = true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, member, rfl⟩)
  have checked := List.all_eq_true.mp other f hf
  cases special with
  | none =>
    simp only [name, present, avoidB, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true] at checked
    exact checked.1.2
  | some spec =>
    change (funName g == spec.fnName) = false at avoid
    simp only [name, present, avoid, avoidB, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true] at checked
    exact checked.1.2

/-- One checked element of the stream hook, in the exact virtual world
computed by the linker. The bound function and both lowering snapshots
are recovered from the accepted checks. -/
def Implements (src : IxCC.Src.Program) (l : Driver.TypedLinked) (slope slack cap : Nat) : Prop :=
  ∃ g ∈ l.boundFunIds,
    l.boundFunIds.find? (fun j => boundFunIntrinsic? src l j == some "ixvm.bytes.pack16_mod") = some g ∧
    (∀ j ∈ l.boundFunIds, boundFunIntrinsic? src l j = some "ixvm.bytes.pack16_mod" ↔ j = g) ∧
    ∃ lp pre desc, l.loweredRaw? = some lp ∧ l.loweredPreFuse? = some pre ∧
      l.paramsDesc? = some desc ∧
      (let w := computeStageABWitnesses l.prepared.environment.source lp
         pre.program.functions desc.byteListDesc (l.boundFunIds.map funName)
       let world := virtualOrigWorldAB (unfusedWorldExcept [l.entry]
         l.prepared.environment.source.world pre.program.functions)
         lp desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2
       CodecBytesBoundSound.BigBoundHookBelow (StructuredEntry.functionsOnly l.firWork)
         l.lowered.cert l.bigNatPlan world [g] (some (slope, slack)) cap)

theorem implements {src : IxCC.Src.Program} {l : Driver.TypedLinked}
    {fuel idx : Nat} {front : Option Driver.Front} {fold : Bool}
    (cut : CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold)
    (ok : checkLinkedB2M16_29 src l = true)
    (room : 1 ≤ slack) : Implements src l slope slack cap := by
  obtain ⟨orig, rawOrig, entries⟩ := V7.catalogue ok
  obtain ⟨g, mem, first, unique, _, _, _, _, _, _, defined⟩ :=
    entries .bytesPack16Mod shipped29B2M16Bindings_has_b2m16.2
  have sym : boundFunIntrinsic? src l g = some "ixvm.bytes.pack16_mod" := (unique g mem).mpr rfl
  obtain ⟨lp, pre, raw, hf, _, _, _, stages, _⟩ := cut.fusedStreamHyps
  cases Option.some.inj (rawOrig.symm.trans raw)
  obtain ⟨desc, hd⟩ := cut.paramsActive
  obtain ⟨root, _, hroot, _⟩ := cut.rootInfo
  obtain ⟨entryAlias, eq, name, _⟩ := cut.aliasSelected
  have stage := (stages desc hd root hroot).2.2.2
  have lib := cut.libNoProgExcept
  simp only [eq, name] at stage lib
  have bytes := cut.bytesPrimWorld (checkLinkedB2M16_29_sound ok).2.2.1
  have adapter : checkAdapters src l = true := by
    simp only [checkLinkedB2M16_29, Bool.and_eq_true] at ok
    exact ok.1.2
  simp only [checkAdapters, hf, Option.any_some] at adapter
  have checked := List.all_eq_true.mp adapter g mem
  simp only [sym, bne_self_eq_false, Bool.false_or] at checked
  obtain ⟨closed, stored⟩ := preserved stage checked mem defined
  obtain ⟨_, chip, execute, _⟩ := unfused (slope := slope) (cap := cap) lib bytes checked room
  refine ⟨g,mem,first,unique,orig,pre,desc,rawOrig,hf,hd,?_⟩
  dsimp only
  intro fid only fd found _ depth bound vs ws h r h' args valid call
  obtain rfl := List.mem_singleton.mp only
  have opt := StreamElimStageBBridge.evalFnN_virtualOrigWorldAB_to_wOpt lib closed (.inr stored) call
  obtain ⟨v, hv, rep⟩ := chip fd found depth bound vs ws h r h' args valid opt
  obtain ⟨k, cost, ran⟩ := execute depth vs v hv
  exact ⟨k, v, cost, ran, rep⟩

/-- info: 'IxCC.AiurBackend.StreamBindings.Pack16.implements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implements

end IxCC.AiurBackend.StreamBindings.Pack16

import IxCCAiur.Driver
import IxCCAiur.CodecPrimLink
import Batteries.Tactic.OpenPrivate

/-! # Byte-list adapter semantics for a checked typed world

The driver checks the field arguments of elaborated `Lists::Node` constructors while retaining
nominal `UInt8::U8` arguments in the input module. The two reports below supply the function
and library contracts needed to transfer an actual execution between the two representations.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.CodecAdapterWorld

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CodecPrimLink
open private CodecPrimLink.adapterTemplates? from IxCCAiur.PrimLinkDefs
open Lower (Fn qualified qualifyExprF hasDoubleColon)
open WitnessIO (ByteStreamRel DataByteListRel)

variable {p : Nat} [Fact (Nat.Prime p)]

/-- Both original functions occur in the checked program and have the indicated prepared forms. -/
structure SelectedPair (lp : TypedLower.LoweredProgram) (d : MonoByteListDesc) : Prop where
  mono : hasDoubleColon d.enumName.toList = false
  dataFn : codecDataByteListToStreamFn d ∈ lp.program.functions
  streamFn : codecStreamToDataByteListFn d ∈ lp.program.functions
  dataPrepared : expectedPreparedFn? lp.program.enums (codecDataByteListToStreamFn d) =
    some { codecDataByteListToStreamFn d with body := codecDataByteListToStreamBody d .field }
  streamPrepared : expectedPreparedFn? lp.program.enums (codecStreamToDataByteListFn d) =
    some { codecStreamToDataByteListFn d with body := codecStreamToDataByteListBody d .field }

private theorem fn_beq_iff (a b : Fn) : (a == b) = true ↔ a = b := by
  rcases a with ⟨n, ts, ps, r, e, i⟩
  rcases b with ⟨n', ts', ps', r', e', i'⟩
  change ((n == n') && ((ts == ts') && ((ps == ps') && ((r == r') && ((e == e') && (i == i')))))) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, Generic.Function.mk.injEq]

local instance : LawfulBEq Fn where
  rfl := fn_beq_iff _ _ |>.mpr rfl
  eq_of_beq := fn_beq_iff _ _ |>.mp

def SelectedPair.check (lp : TypedLower.LoweredProgram) (d : MonoByteListDesc) : Bool :=
  let a := codecDataByteListToStreamFn d
  let b := codecStreamToDataByteListFn d
  !hasDoubleColon d.enumName.toList &&
    lp.program.functions.contains a && lp.program.functions.contains b &&
    (expectedPreparedFn? lp.program.enums a == some { a with body := codecDataByteListToStreamBody d .field }) &&
    (expectedPreparedFn? lp.program.enums b == some { b with body := codecStreamToDataByteListBody d .field })

theorem SelectedPair.of_check {lp : TypedLower.LoweredProgram} {d : MonoByteListDesc}
    (h : SelectedPair.check lp d = true) : SelectedPair lp d := by
  simp [SelectedPair.check, and_assoc] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Resolve the byte-list type named by the checked entry descriptor and certify its two helpers. -/
def selectData? (lp : TypedLower.LoweredProgram) (dataId : Nat) : Option MonoByteListDesc := do
  let d ← findMonoByteListDesc lp.program.enums (.named (TypedRep.dataName dataId) [])
  if SelectedPair.check lp d then some d else none

theorem selected_of_data? {lp : TypedLower.LoweredProgram} {dataId : Nat} {d : MonoByteListDesc}
    (h : selectData? lp dataId = some d) : SelectedPair lp d := by
  unfold selectData? at h
  cases hs : findMonoByteListDesc lp.program.enums (.named (TypedRep.dataName dataId) []) with
  | none => simp [hs] at h
  | some desc =>
    by_cases hk : SelectedPair.check lp desc = true
    · have eq : desc = d := by simpa [hs, hk] using h
      exact eq ▸ SelectedPair.of_check hk
    · simp [hs, hk] at h

#guard Id.run do
  let d : MonoByteListDesc := ⟨"D4", "C14", "C21"⟩
  let e : Generic.EnumDecl := { name := "D4", constructors :=
    [⟨"C14", []⟩, ⟨"C21", [.field, .ptr (.named "D4" [])]⟩] }
  let a := codecDataByteListToStreamFn d
  let b := codecStreamToDataByteListFn d
  let mk (fs : List Fn) : TypedLower.LoweredProgram :=
    { program := { enums := [e], functions := fs }, tier := .none,
      exportReps := [], demand := {}, cert := default }
  return selectData? (mk [a, b]) 4 == some d &&
    (selectData? (mk [a]) 4).isNone &&
    (selectData? (mk [a, { b with body := .tuple [] }]) 4).isNone

private theorem checkedFn {s : Source (ZMod p)} {lp : TypedLower.LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec} {f : Fn}
    (h : (Driver.typedWorldReportOfSource s lp aliasSpec?).functions = true)
    (hm : f ∈ lp.program.functions) : checkPreparedFunction s lp.program.enums f = true := by
  change ((lp.program.functions.filter fun g => !checkPreparedFunction s lp.program.enums g).map
    (·.name)).isEmpty = true at h
  have empty : (lp.program.functions.filter fun g => !checkPreparedFunction s lp.program.enums g) = [] := by
    simpa using List.isEmpty_iff.mp h
  cases he : checkPreparedFunction s lp.program.enums f with
  | true => rfl
  | false =>
    have mem : f ∈ lp.program.functions.filter (fun g => !checkPreparedFunction s lp.program.enums g) :=
      List.mem_filter.mpr ⟨hm, by simp [he]⟩
    rw [empty] at mem
    exact False.elim (List.not_mem_nil mem)

/-- The stored and elaborated adapter templates for a named function in this enum table. -/
abbrev templates (enums : List Generic.EnumDecl) (name : String) : Option (Fn × Fn) :=
  CodecPrimLink.adapterTemplates? enums name

/-- When the qualified nominal body differs from the elaborated program, a green world report
identifies both compiler templates, the entire original function, and its exact prepared body. -/
theorem exactTemplates_of_nominal_mismatch {s : Source (ZMod p)} {lp : TypedLower.LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec} {f : Fn}
    (hr : (Driver.typedWorldReportOfSource s lp aliasSpec?).functions = true)
    (hm : f ∈ lp.program.functions) (nominal : World.checkFunction s f = false) :
    ∃ source prepared, templates lp.program.enums f.name = some (source, prepared) ∧
      f = source ∧ prepared ≠ f ∧ World.checkFunction s prepared = true := by
  have h := checkedFn hr hm
  cases ht : CodecPrimLink.adapterTemplates? lp.program.enums f.name with
  | none => simp [checkPreparedFunction, expectedPreparedFn?, ht, nominal] at h
  | some pair =>
    rcases pair with ⟨source, prepared⟩
    by_cases same : f = source
    · have equal : (f == source) = true := (fn_beq_iff _ _).2 same
      have hk : World.checkFunction s prepared = true := by
        simpa only [checkPreparedFunction, expectedPreparedFn?, ht, equal, ite_true, Option.any_some] using h
      refine ⟨source, prepared, ht, same, ?_, hk⟩
      intro eq
      simp [eq, nominal] at hk
    · simp [checkPreparedFunction, expectedPreparedFn?, ht, same] at h

private theorem boundFn {s : Source (ZMod p)} {enums : List Generic.EnumDecl} {f prepared : Fn}
    (he : expectedPreparedFn? enums f = some prepared)
    (hc : checkPreparedFunction s enums f = true) :
    Gadgets.WorldHasFn s.world (qualified prepared.name) (prepared.params.map Prod.fst)
      (qualifyExprF (ZMod p) prepared.body) := by
  have hk : World.checkFunction s prepared = true := by
    simpa [checkPreparedFunction, he] using hc
  exact World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) hk

private theorem baseContracts {s : Source (ZMod p)} {lp : TypedLower.LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    (hu : usesCodecPrimLibrary lp.program.functions = true)
    (hl : (Driver.typedWorldReportOfSource s lp aliasSpec?).library = true) :
    CodecPrimSpec.CodecPrimBaseContracts s.world := by
  change (_ && Driver.checkAllPrimsLinkedWorld s lp aliasSpec?) = true at hl
  simp only [Bool.and_eq_true] at hl
  have h := hl.2
  simp only [Driver.checkAllPrimsLinkedWorld, hu, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact (CodecPrimSpec.codecPrimWorld_of_check h.1.2).base

structure Contracts (s : Source (ZMod p)) (d : MonoByteListDesc) : Prop where
  toStream : ∀ {bs : List UInt8} {v r} {h h'},
    DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs v →
    EvalFn s.world (qualified (codecDataByteListToStreamName d)) [v] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' bs r
  toByteList : ∀ {bs : List UInt8} {v r} {h h'},
    ByteStreamRel h bs v →
    EvalFn s.world (qualified (codecStreamToDataByteListName d)) [v] h r h' →
    Heap.Extends h h' ∧ DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h' bs r

/-- Both directions obtain their byte and heap contracts from the driver's two green reports. -/
theorem contracts_of_worldReport {s : Source (ZMod p)} {lp : TypedLower.LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec} {d : MonoByteListDesc}
    (fc : Gadgets.FieldCompatible (ZMod p)) (selected : SelectedPair lp d)
    (hu : usesCodecPrimLibrary lp.program.functions = true)
    (hl : (Driver.typedWorldReportOfSource s lp aliasSpec?).library = true)
    (hf : (Driver.typedWorldReportOfSource s lp aliasSpec?).functions = true) : Contracts s d := by
  have base := baseContracts hu hl
  have read := boundFn selected.dataPrepared (checkedFn hf selected.dataFn)
  have write := boundFn selected.streamPrepared (checkedFn hf selected.streamFn)
  exact ⟨eval_codecDataByteListToStream_sound fc base d selected.mono read,
    eval_codecStreamToDataByteList_sound base d selected.mono write⟩

/-- A checked call to each conversion preserves the exact bytes and extends the initial heap. -/
theorem roundTrip_of_worldReport {s : Source (ZMod p)} {lp : TypedLower.LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec} {d : MonoByteListDesc}
    (fc : Gadgets.FieldCompatible (ZMod p)) (selected : SelectedPair lp d)
    (hu : usesCodecPrimLibrary lp.program.functions = true)
    (hl : (Driver.typedWorldReportOfSource s lp aliasSpec?).library = true)
    (hf : (Driver.typedWorldReportOfSource s lp aliasSpec?).functions = true)
    {bs : List UInt8} {input stream output : SourceValue (ZMod p)} {h hi ho : Heap (ZMod p)}
    (valid : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs input)
    (toStream : EvalFn s.world (qualified (codecDataByteListToStreamName d)) [input] h stream hi)
    (toData : EvalFn s.world (qualified (codecStreamToDataByteListName d)) [stream] hi output ho) :
    Heap.Extends h ho ∧ ByteStreamRel hi bs stream ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor ho bs output := by
  have contracts := contracts_of_worldReport fc selected hu hl hf
  obtain ⟨h₁, bytes⟩ := contracts.toStream valid toStream
  obtain ⟨h₂, result⟩ := contracts.toByteList bytes toData
  exact ⟨h₁.trans h₂, bytes, result⟩

/-- info: 'IxCC.AiurBackend.CodecAdapterWorld.roundTrip_of_worldReport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms roundTrip_of_worldReport

/-- info: 'IxCC.AiurBackend.CodecAdapterWorld.exactTemplates_of_nominal_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exactTemplates_of_nominal_mismatch

end IxCC.AiurBackend.CodecAdapterWorld

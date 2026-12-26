import Ix.Cert.ProgramBridge.Link
import Ix.Cert.ProgramBridge.RootCheck
import Ix.Cert.IxVMBridge.RootCheckCommon

set_option autoImplicit false

/-! # The root message of an entry with field-tuple arguments, from runnable checks

For an entry with field-tuple parameters of widths `widths` and unit result, `RootChecksOf`
states the checks `rootChecksOfB` runs at the zero input, and `rootFactsOf_of_checks` builds
the root-message facts `RootFactsOf … tupleArgs tupleWords` on every input from them: the root
messages on two inputs differ only in their words, so their channel and shapes, which the
signature and shape checks read, do not depend on the input, and a tuple of field words decodes
whatever its words are (`Ix.Cert.IxVMBridge.decode_fieldTuple`).

`programLink_formalKey_of_checks` is the link for the Lean-computed key of a program with only
runnable hypotheses: the certificate and the key are built (`buildExportedOf`, the execution
export, `formalKeyOfCertOf`), the key has a pinned system, and `rootChecksOfB` passes at the
callable numbering `callableIndexFast` of the certificate's bytecode.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling (trimZeros)
open Aiur.Tiling.Bridge (encode Shaped)
open Aiur.Tiling.Grouped (allChips)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.IxVMBridge (fieldTupleTy unitWireFp shapedCheckFast shapedCheckFast_spec
  shapedCheck_of_shaped shaped_congr decode_fieldTuple pointerFree_fieldTuple
  callableIndexFast callableIndexFast_eq)

variable {source : Aiur.Generic.Source Fp} {entry : String} {id : String → Except String Nat}
  {widths : List ℕ}

/-! ## Field-tuple messages -/

theorem tupleWires_shape (p : TuplePub widths) :
    (tupleWires p).map Erasure.shape = widths.map fun n => (fieldTupleTy n, n) := by
  obtain ⟨ws, rfl⟩ := p
  simp [tupleWires, Erasure.shape, Function.comp_def]

theorem tupleWires_words (p : TuplePub widths) :
    (tupleWires p).flatMap WireValue.words = tupleWords p := by
  simp [tupleWires, tupleWords, List.flatMap_map]

theorem tupleWords_length (p : TuplePub widths) : (tupleWords p).length = widths.sum := by
  obtain ⟨ws, rfl⟩ := p
  simp [tupleWords]

theorem rootMessageOf_channel (cert : CompiledCertOf source entry id) (p : TuplePub widths) :
    (rootMessageOf cert p).channel = entry := by
  unfold rootMessageOf Erasure.message
  split <;> rfl

theorem messageShape_entryMessageOf (p p' : TuplePub widths) :
    Erasure.messageShape (entryMessageOf entry p) =
      Erasure.messageShape (entryMessageOf entry p') := by
  simp only [Erasure.messageShape, entryMessageOf, tupleWires_shape]

theorem messageShape_rootMessageOf (cert : CompiledCertOf source entry id)
    (p p' : TuplePub widths) :
    Erasure.messageShape (rootMessageOf cert p) = Erasure.messageShape (rootMessageOf cert p') := by
  simp only [rootMessageOf, Erasure.message, entryMessageOf]
  by_cases h : Erasure.dynamic cert.compiled.system entry = true <;>
    simp [h, Erasure.messageShape, Erasure.flatten, Erasure.shape, Erasure.pack, unitWireFp,
      tupleWires_words, tupleWords_length, tupleWires_shape]

/-- The words of the root message are the channel, the entry's callable number and the
argument words, with no output words. -/
theorem encode_rootMessageOf (cert : CompiledCertOf source entry id) (callableId : String → Nat)
    (p : TuplePub widths) :
    encode callableId (rootMessageOf cert p) =
      (1 : Fp) :: (callableId entry : Fp) :: tupleWords p := by
  unfold rootMessageOf Erasure.message
  split <;>
    simp [encode, Erasure.flatten, entryMessageOf, unitWireFp, tupleWires_words,
      Aiur.Tiling.Bridge.CALL]

theorem decode_tupleWire (decls : Declarations) {w : WireValue Fp} (p : TuplePub widths)
    (hw : w ∈ tupleWires p) : ∃ v, w.decode decls = some v := by
  simp only [tupleWires, List.mem_map] at hw
  obtain ⟨ws, -, rfl⟩ := hw
  exact ⟨_, decode_fieldTuple decls ws⟩

theorem wellFormed_rootMessageOf (cert : CompiledCertOf source entry id) (decls : Declarations)
    (p : TuplePub widths) : (rootMessageOf cert p).WellFormed decls := by
  unfold rootMessageOf Erasure.message
  split
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [Erasure.flatten, List.mem_singleton] at ha
      subst ha
      exact ⟨_, decode_fieldTuple decls ((entryMessageOf entry p).args.flatMap WireValue.words)⟩
    · exact ⟨_, decode_fieldTuple decls ((entryMessageOf entry p).result.words)⟩
  · refine ⟨fun a ha => decode_tupleWire decls p ha, ?_⟩
    exact ⟨_, by simpa [entryMessageOf, unitWireFp] using decode_fieldTuple decls []⟩

theorem publicArguments_rootMessageOf (cert : CompiledCertOf source entry id)
    (decls : Declarations) (p : TuplePub widths) :
    (rootMessageOf cert p).PublicArguments decls := by
  intro a ha
  unfold rootMessageOf Erasure.message at ha
  split at ha
  · simp only [Erasure.flatten, List.mem_singleton] at ha
    subst ha
    simpa [Erasure.pack] using pointerFree_fieldTuple decls _
  · simp only [entryMessageOf, tupleWires, List.mem_map] at ha
    obtain ⟨ws, -, rfl⟩ := ha
    exact pointerFree_fieldTuple decls _

theorem decodesValues_tuple (decls : Declarations) (p : TuplePub widths) :
    DecodesValues decls (tupleWires p) (entryValues (tupleArgs p)) := by
  unfold DecodesValues tupleWires entryValues tupleArgs
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun ws _ => ?_
  rw [decode_fieldTuple]
  simp [Value.mapAddress]

/-! ## The checks -/

/-- **The checks of the root message**, at the zero input. -/
structure RootChecksOf (cert : CompiledCertOf source entry id) (widths : List ℕ)
    (callableId : String → Nat) (idx : ℕ) : Prop where
  notRecursive : cert.cfg.recursive entry = false
  notRange : entry ∉ cert.cfg.names
  signed : Erasure.Signed cert.compiled.system (entryMessageOf entry (zeroPub widths))
  shaped : Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
    callableId (rootMessageOf cert (zeroPub widths)) (2 ^ 63) = true
  ctx : (Depth.system cert.cfg cert.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootMessageOf cert (zeroPub widths)) = .ok ()
  entryIndex : callableId entry = idx

/-- **The root-message facts on every input, from the checks at the zero input.** -/
def rootFactsOf_of_checks {cert : CompiledCertOf source entry id} {callableId : String → Nat}
    {idx : ℕ} (h : RootChecksOf cert widths callableId idx) :
    RootFactsOf cert callableId idx (tupleArgs (widths := widths)) (tupleWords (widths := widths))
    where
  rootOf := rootMessageOf cert
  wiresOf := tupleWires
  output := unitWireFp
  result := .tuple []
  signed p := by
    intro target ht
    show Erasure.messageShape (entryMessageOf entry p) = _
    rw [messageShape_entryMessageOf p (zeroPub widths)]
    exact h.signed target ht
  rooted p := by
    unfold Depth.erase
    rw [rootMessageOf_channel, h.notRecursive]
    rfl
  outside p := by
    rw [rootMessageOf_channel]
    exact h.notRange
  arguments p := decodesValues_tuple _ p
  decoded := by
    simpa [unitWireFp] using decode_fieldTuple cert.specialized.program.enums []
  rootEncode p := by
    rw [encode_rootMessageOf, h.entryIndex]
    rfl
  shaped p := by
    rw [shaped_congr ((rootMessageOf_channel cert p).trans
      (rootMessageOf_channel cert (zeroPub widths)).symm)
      (messageShape_rootMessageOf cert p (zeroPub widths))]
    exact h.shaped
  ctxEmpty p := by
    obtain ⟨-, -, hrom, hwf⟩ := System.checkContext_iff.mp h.ctx
    exact System.checkContext_iff.mpr ⟨wellFormed_rootMessageOf cert _ p,
      publicArguments_rootMessageOf cert _ p, hrom, hwf⟩

theorem rootChecksOfB_spec {cert : CompiledCertOf source entry id} {callableId : String → Nat}
    {idx : ℕ} (h : rootChecksOfB cert widths callableId idx = true) :
    RootChecksOf cert widths callableId idx := by
  simp only [rootChecksOfB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hrec, hnames⟩, hsig⟩, hshaped⟩, hctx⟩, hidx⟩ := h
  refine ⟨hrec, ?_, ?_, shapedCheck_of_shaped (shapedCheckFast_spec hshaped), ?_, hidx⟩
  · intro hmem
    rw [List.contains_eq_any_beq] at hnames
    simp only [List.any_eq_false, beq_iff_eq] at hnames
    exact hnames _ hmem rfl
  · intro target ht
    rw [show (entryMessageOf entry (zeroPub widths)).channel = entry from rfl] at ht
    rw [ht] at hsig
    exact of_decide_eq_true hsig
  · revert hctx
    cases (Depth.system cert.cfg cert.prepared.system).checkContext (Erasure.rawROM ⟨[]⟩)
      (rootMessageOf cert (zeroPub widths)) with
    | ok u => intro _; cases u; rfl
    | error e => intro h; cases h

/-- **The link for the Lean-computed key of an entry with field-tuple arguments and unit
result, from runnable checks only.** The key `formalKeyOfCertOf` computes, with entry index
`entryIdx`, from the certificate `buildExportedOf source entry groups` builds, with pinned system
`sys`, commits to the root of the fixed traces `T` of the certificate's bytecode and satisfies
`ProgramLink source entry key sys T entryIdx tupleArgs tupleWords`, when `rootChecksOfB` passes
at the callable numbering `callableIndexFast` of that bytecode. -/
theorem programLink_formalKey_of_checks {groups : List (String × List String)}
    {cert : CompiledCertOf source entry id} {ex : Aiur.Execution.Export Fp} {entryIdx : ℕ}
    {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert widths (callableIndexFast (certBytecodeOf cert ex)) entryIdx =
      true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      Nonempty (ProgramLink source entry key sys T entryIdx (tupleArgs (widths := widths))
        (tupleWords (widths := widths))) := by
  rw [callableIndexFast_eq] at hchk
  exact programLink_formalKey hb hex hk hsys (rootFactsOf_of_checks (rootChecksOfB_spec hchk))

/-- The runnable root checks construct a link with the unit result decoded by the public ABI. -/
theorem programLink_unit_of_checks {groups : List (String × List String)}
    {cert : CompiledCertOf source entry id} {ex : Aiur.Execution.Export Fp} {entryIdx : ℕ}
    {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert widths (callableIndexFast (certBytecodeOf cert ex)) entryIdx =
      true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx (tupleArgs (widths := widths))
        (tupleWords (widths := widths)), L.result = .tuple [] := by
  rw [callableIndexFast_eq] at hchk
  exact programLink_formalKey_result hb hex hk hsys (rootFactsOf_of_checks (rootChecksOfB_spec hchk))

/-- Exact-certificate companion of `programLink_unit_of_checks`: constructs the unit-result
`ProgramLink` from runnable checks while preserving `(⟨L.id, L.cert⟩ = ⟨id, cert⟩)`. -/
theorem programLink_unit_exact_of_checks {groups : List (String × List String)}
    {cert : CompiledCertOf source entry id} {ex : Aiur.Execution.Export Fp} {entryIdx : ℕ}
    {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert widths (callableIndexFast (certBytecodeOf cert ex)) entryIdx =
      true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx (tupleArgs (widths := widths))
        (tupleWords (widths := widths)),
        L.result = .tuple [] ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  obtain ⟨ex', hex', hid⟩ := buildExportedOf_id hb
  rw [hex] at hex'
  cases hex'
  rw [callableIndexFast_eq] at hchk
  exact programLink_formalKey_exact_of_id hid hk hsys (rootFactsOf_of_checks (rootChecksOfB_spec hchk))

/-- Export-supplied companion of `programLink_unit_exact_of_checks` for `buildFromExport`
(covering exports such as `Modules.Prepared.exportExecutionFromInlined` used by
`aggregation-c`). -/
theorem programLink_unit_exact_fromExport_of_checks {groups : List (String × List String)}
    {ex : Aiur.Execution.Export Fp} {cert : CompiledCertOf source entry id} {entryIdx : ℕ}
    {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hb : buildFromExport source entry groups ex = .ok ⟨id, cert⟩)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert widths (callableIndexFast (certBytecodeOf cert ex)) entryIdx =
      true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx (tupleArgs (widths := widths))
        (tupleWords (widths := widths)),
        L.result = .tuple [] ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  rw [callableIndexFast_eq] at hchk
  exact programLink_formalKey_exact_of_id (buildFromExport_id hb) hk hsys
    (rootFactsOf_of_checks (rootChecksOfB_spec hchk))

/-- Vectorized companion of `programLink_unit_of_checks`. -/
theorem vectorizedProgramLink_unit_of_checks {groups : List (String × List String)}
    {vcert : CompiledVectorizedCertOf source entry id} {ex : Aiur.Execution.Export Fp}
    {entryIdx : ℕ} {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hb : buildExportedOf source entry groups = .ok ⟨id, vcert.base⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfVectorizedCertOf vcert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB vcert.base widths (callableIndexFast (certBytecodeOf vcert.base ex))
      entryIdx = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : VectorizedProgramLink source entry key sys T entryIdx (tupleArgs (widths := widths))
        (tupleWords (widths := widths)), L.result = .tuple [] := by
  rw [callableIndexFast_eq] at hchk
  exact vectorizedProgramLink_formalKey_result hb hex hk hsys
    (rootFactsOf_of_checks (rootChecksOfB_spec hchk))

end Ix.Cert.ProgramBridge

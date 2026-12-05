import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.ConditionalSound
import IxCCAiur.IxVM.AxiomsTreeSemantics
import IxCK.Kernel.SetTheory.FiniteChain
import Ix.Cert.ProgramBridge.ModulesBridge
import Ix.Cert.ProgramBridge.CompiledPackage
import Ix.Cert.ProgramBridge.Consumer
import Ix.Cert.IxVMBridge.Imported
import Ix.Cert.IxVMBridge.TwoRun
import Ix.Cert.IxVMBridge.ClaimsBytes
import Ix.Cert.IxVMBridge.Budget

/-! # End-to-End Probabilistic & Semantic Chain for Compiled IxVM (`IxCCAiur.IxVM.CompiledChain`)

Composes the pure certified IxVM kernel soundness stack (`VerifySemantics`, `ConditionalSound`,
`AxiomsTreeSemantics`), the serialized `.ixa` / pinned-key / modules bridge (`CompiledPackage`,
`ModulesBridge`), and CertiFRI probabilistic random-oracle extraction + two-run composition
(`ProgramBridge.Consumer`, `IxVMBridge.Imported`, `IxVMBridge.TwoRun`) over any compiled IxVM
program satisfying `VerifiedIxVMProgram source entry` (discharged by
`CompiledVerifyBridge.CertifiedIxVMLinked.verify_eq_one_bounded`):

1. **Compiler-to-Semantics Interface (`VerifiedIxVMProgram`):**
   - Cleanly separates compiler backend lowering (`CompiledVerifyBridge`) from kernel
     semantics and probabilistic extraction: any `EvalFn source.world entry [digest8Value d8]`
     yields a byte-valid `p : VerifyParams` (`ParamsByteListOk p`) with
     `IxCCAiur.IxVM.verify p d.w0..d.w7 = 1` (zero `Wire` IO placeholders and zero
     deterministic `CompiledLeafCircuitWitness.extract`).
2. **Unified Non-Vacuous Kernel Conclusion (`IxVMCompiledConclusion`) & Two-Run Composition:**
   - Covers both self-contained (`VerifySemantics`) and sharded (`ConditionalSound`)
     `Check`, `CheckEnv`, `Eval`, and `Binding` claims, `Contains` claims, validator `10`/`11`
     Merkle-authenticated non-empty `eval_root` (`AxiomsTreeSemantics`), and strictly non-empty
     certified environments (`env.consts ≠ []`, never satisfied by `Env.empty`).
   - Composes an accepted `Binding` run with an accepted typing run sharing `bindingAddr`
     (`IxVMTwoRunConclusion`, `ixvmTwoRunConclusion_of_conclusions`).
3. **Probabilistic Single-Run, Two-Run, and `.ixa` Package/VK Pinning Headlines:**
   - `compiledIxVMConclusion_of_fieldPlainBase` (direct CertiFRI base-field statement lift),
   - `compiled_ixvm_package_single_run_soundness` (`.ixa` + VK pin at `ixvmClaimLength = 10` +
     random-oracle single-run `tightBound`),
   - `compiled_ixvm_package_two_run_soundness` (`.ixa` + VK pin at `ixvmClaimLength = 10` +
     random-oracle two-run `prob_twoBatch_le` delivering `IxVMTwoRunConclusion V dA dB`).
4. **Concrete Fixture Non-Vacuity & Axiom Locks:**
   - Positive and negative-mutation `#guard` checks on `IxCCAiur.IxVM.verify`, plus
     `#guard_msgs #print axioms` pinning standard axioms `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledChain

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.Stark (System Profile)
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf callableIndexOf romWidthsOfPlan)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire (DigestWords ByteList parseAddrWords digestWordsToByteList)
open IxCCAiur.IxVM.IxonWire (WRoleTable allRolesBoundB)
open IxCCAiur.IxVM.ClaimVerify (parseClaimContext validatorAllowsNativePrims)
open IxCCAiur.IxVM.VerifySemantics
open IxCCAiur.IxVM.ConditionalSound
open IxCCAiur.IxVM.AxiomsTreeSemantics
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)

universe w

/-! ## Section 1: Compiler-to-PureVerify Interface -/

/-- Decode an 8-word Goldilocks public digest `Digest8` into `Wire.DigestWords`,
definitionally equal to `CompiledVerifyBridge.digestWordsOfFields8`. -/
def digestWordsOfDigest8 (d : Digest8) : DigestWords :=
  ⟨(d 0).val, (d 1).val, (d 2).val, (d 3).val,
   (d 4).val, (d 5).val, (d 6).val, (d 7).val⟩

/-- Compiler-side soundness contract satisfied by any certified compiled IxVM program
(discharged by `CompiledVerifyBridge.CertifiedIxVMLinked.verify_eq_one_bounded`):
every accepted Aiur source execution at `(entry, [digest8Value d8])` yields a byte-valid
`VerifyParams` accepted by the pure verifier `IxCCAiur.IxVM.verify` at `digestWordsOfDigest8 d8`. -/
def VerifiedIxVMProgram (source : Generic.Source Fp) (entry : String) : Prop :=
  ∀ (d8 : Digest8) (h' : Heap Fp),
    EvalFn source.world entry [digest8Value d8] [] (.tuple []) h' →
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      let d := digestWordsOfDigest8 d8
      ParamsByteListOk p ∧
      IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1

/-! ## Section 1b: `--params-entry` 8-Scalar-Field ABI Root Checks & Trace-Bounded Interface -/

/-- Source arguments for `--params-entry` (`(d0..d7 : Field) -> ()`): 8 scalar field values. -/
def fields8Args (d : Digest8) : List (SourceValue Fp) :=
  (List.ofFn d).map .field

/-- Wire arguments for `--params-entry` (`(d0..d7 : Field) -> ()`): 8 scalar field wires. -/
def fields8Wires (d : Digest8) : List (Aiur.WireValue Fp) :=
  (List.ofFn d).map fun x => ⟨.field, [x]⟩

/-- Zero 8-word digest used for runnable root-message checks. -/
def zeroDigest8 : Digest8 := fun _ => 0

/-- Source entry message of `--params-entry` on `d : Digest8`, returning `()`. -/
def entryMessageFields8 (entry : String) (d : Digest8) : Aiur.Circuit.Message Fp :=
  ⟨entry, fields8Wires d, Ix.Cert.IxVMBridge.unitWireFp⟩

/-- Compiled root message of `--params-entry` on `d : Digest8`. -/
def rootMessageFields8 {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (d : Digest8) : Aiur.Circuit.Message Fp :=
  Aiur.Circuit.Erasure.message cert.compiled.system (entryMessageFields8 entry d)

/-- Runnable root-message check for `--params-entry` 8-scalar-field entries `(d0..d7 : Field) -> ()`,
matching `Ix.Cert.ProgramBridge.rootChecksOfB` with scalar `.field` parameters instead of `[Field; 8]`. -/
def rootChecksFields8B {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (idx : ℕ) : Bool :=
  !cert.cfg.recursive entry &&
    !cert.cfg.names.contains entry &&
    (match cert.compiled.system.findChip? entry with
      | some target =>
        decide (Aiur.Circuit.Erasure.messageShape (entryMessageFields8 entry zeroDigest8) =
          Aiur.Circuit.Erasure.signature target)
      | none => true) &&
    Ix.Cert.IxVMBridge.shapedCheckFast
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (Aiur.Tiling.Grouped.allChips cert.plan) callableId
      (rootMessageFields8 cert zeroDigest8) (2 ^ 63) &&
    (match (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system).checkContext
        (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) (rootMessageFields8 cert zeroDigest8) with
      | .ok () => true
      | .error _ => false) &&
    callableId entry == idx

/-- Unpacked propositional root checks for `--params-entry` 8-scalar-field entries. -/
structure RootChecksFields8 {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (idx : ℕ) : Prop where
  notRecursive : cert.cfg.recursive entry = false
  notRange : entry ∉ cert.cfg.names
  signed : Aiur.Circuit.Erasure.Signed cert.compiled.system (entryMessageFields8 entry zeroDigest8)
  shaped : Aiur.Tiling.Bridge.Shaped.check
    (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
    (Aiur.Tiling.Grouped.allChips cert.plan)
    callableId (rootMessageFields8 cert zeroDigest8) (2 ^ 63) = true
  ctx : (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system).checkContext
    (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) (rootMessageFields8 cert zeroDigest8) = .ok ()
  entryIndex : callableId entry = idx

private theorem layout_field (decls : Aiur.Declarations) :
    decls.layout .field = .ok .field := by
  unfold Aiur.Declarations.layout
  rw [Aiur.Ty.checkNames]
  show Aiur.Declarations.expand decls (decls.length + 1) .field = _
  rw [Aiur.Declarations.expand, Aiur.Ty.layoutWith]

private theorem decode_field_wire (decls : Aiur.Declarations) (x : Fp) :
    Aiur.WireValue.decode decls ⟨.field, [x]⟩ = some (.field x) := by
  unfold Aiur.WireValue.decode
  simp only [layout_field, Except.toOption]
  show (do
    let decoded ← Aiur.Layout.decode .field [x]
    if decoded.hasType decls .field then some decoded else none) = _
  rw [Aiur.Layout.decode]
  simp [Aiur.Value.hasType, Aiur.Value.type]

private theorem pointerFree_field (decls : Aiur.Declarations) :
    Aiur.Ty.pointerFree decls .field = true := by
  unfold Aiur.Ty.pointerFree
  rw [layout_field]
  simp only
  rw [Aiur.Layout.pointerFree]

private theorem fields8Wires_shape (d : Digest8) :
    (fields8Wires d).map Aiur.Circuit.Erasure.shape = List.replicate 8 (.field, 1) := by
  unfold fields8Wires
  rw [List.map_map]
  refine List.ext_getElem (by simp) (fun i hi _ => ?_)
  simp [Aiur.Circuit.Erasure.shape]

private theorem fields8Wires_words (d : Digest8) :
    (fields8Wires d).flatMap Aiur.WireValue.words = List.ofFn d := by
  unfold fields8Wires
  rw [List.flatMap_map]
  induction (List.ofFn d) with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem rootMessageFields8_channel {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) (d : Digest8) :
    (rootMessageFields8 cert d).channel = entry := by
  unfold rootMessageFields8 Aiur.Circuit.Erasure.message
  split <;> rfl

private theorem messageShape_entryMessageFields8 (entry : String) (d d' : Digest8) :
    Aiur.Circuit.Erasure.messageShape (entryMessageFields8 entry d) =
      Aiur.Circuit.Erasure.messageShape (entryMessageFields8 entry d') := by
  simp only [Aiur.Circuit.Erasure.messageShape, entryMessageFields8, fields8Wires_shape]

private theorem messageShape_rootMessageFields8 {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) (d d' : Digest8) :
    Aiur.Circuit.Erasure.messageShape (rootMessageFields8 cert d) =
      Aiur.Circuit.Erasure.messageShape (rootMessageFields8 cert d') := by
  simp only [rootMessageFields8, Aiur.Circuit.Erasure.message, entryMessageFields8]
  by_cases h : Aiur.Circuit.Erasure.dynamic cert.compiled.system entry = true <;>
    simp [h, Aiur.Circuit.Erasure.messageShape, Aiur.Circuit.Erasure.flatten,
      Aiur.Circuit.Erasure.shape, Aiur.Circuit.Erasure.pack, Ix.Cert.IxVMBridge.unitWireFp,
      fields8Wires_words, fields8Wires_shape]

private theorem encode_rootMessageFields8 {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (d : Digest8) :
    Aiur.Tiling.Bridge.encode callableId (rootMessageFields8 cert d) =
      (1 : Fp) :: (callableId entry : Fp) :: List.ofFn d := by
  unfold rootMessageFields8 Aiur.Circuit.Erasure.message
  split <;>
    simp [Aiur.Tiling.Bridge.encode, Aiur.Circuit.Erasure.flatten, entryMessageFields8,
      Ix.Cert.IxVMBridge.unitWireFp, fields8Wires_words, Aiur.Tiling.Bridge.CALL]

private theorem wellFormed_rootMessageFields8 {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Aiur.Declarations) (d : Digest8) :
    (rootMessageFields8 cert d).WellFormed decls := by
  unfold rootMessageFields8 Aiur.Circuit.Erasure.message
  split
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [Aiur.Circuit.Erasure.flatten, List.mem_singleton] at ha
      subst ha
      exact ⟨_, Ix.Cert.IxVMBridge.decode_fieldTuple decls
        ((entryMessageFields8 entry d).args.flatMap Aiur.WireValue.words)⟩
    · exact ⟨_, Ix.Cert.IxVMBridge.decode_fieldTuple decls
        ((entryMessageFields8 entry d).result.words)⟩
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [entryMessageFields8, fields8Wires, List.mem_map] at ha
      obtain ⟨x, _, rfl⟩ := ha
      exact ⟨_, decode_field_wire decls x⟩
    · exact ⟨_, by simpa [entryMessageFields8, Ix.Cert.IxVMBridge.unitWireFp] using
        Ix.Cert.IxVMBridge.decode_fieldTuple decls []⟩

private theorem publicArguments_rootMessageFields8 {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Aiur.Declarations) (d : Digest8) :
    (rootMessageFields8 cert d).PublicArguments decls := by
  intro a ha
  unfold rootMessageFields8 Aiur.Circuit.Erasure.message at ha
  split at ha
  · simp only [Aiur.Circuit.Erasure.flatten, List.mem_singleton] at ha
    subst ha
    simpa [Aiur.Circuit.Erasure.pack] using Ix.Cert.IxVMBridge.pointerFree_fieldTuple decls _
  · simp only [entryMessageFields8, fields8Wires, List.mem_map] at ha
    obtain ⟨x, _, rfl⟩ := ha
    exact pointerFree_field decls

private theorem decodesValues_fields8 (decls : Aiur.Declarations) (d : Digest8) :
    Aiur.DecodesValues decls (fields8Wires d) (Aiur.entryValues (fields8Args d)) := by
  unfold Aiur.DecodesValues fields8Wires Aiur.entryValues fields8Args
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun x _ => ?_
  rw [decode_field_wire]
  simp [Aiur.Value.mapAddress]

/-- Build `RootFactsOf` for the `--params-entry` 8-scalar-field ABI `(d0..d7 : Field) -> ()`
from `RootChecksFields8` at the zero digest. -/
def rootFactsFields8_of_checks {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {idx : ℕ}
    (h : RootChecksFields8 cert callableId idx) :
    RootFactsOf cert callableId idx fields8Args (fun d => List.ofFn d) where
  rootOf := rootMessageFields8 cert
  wiresOf := fields8Wires
  output := Ix.Cert.IxVMBridge.unitWireFp
  result := .tuple []
  signed d := by
    intro target ht
    show Aiur.Circuit.Erasure.messageShape (entryMessageFields8 entry d) = _
    rw [messageShape_entryMessageFields8 entry d zeroDigest8]
    exact h.signed target ht
  rooted d := by
    unfold Aiur.Optimized.Depth.erase
    rw [rootMessageFields8_channel, h.notRecursive]
    rfl
  outside d := by
    rw [rootMessageFields8_channel]
    exact h.notRange
  arguments d := decodesValues_fields8 _ d
  decoded := by
    simpa [Ix.Cert.IxVMBridge.unitWireFp] using
      Ix.Cert.IxVMBridge.decode_fieldTuple cert.specialized.program.enums []
  rootEncode d := by
    rw [encode_rootMessageFields8, h.entryIndex]
    rfl
  shaped d := by
    rw [Ix.Cert.IxVMBridge.shaped_congr
      ((rootMessageFields8_channel cert d).trans (rootMessageFields8_channel cert zeroDigest8).symm)
      (messageShape_rootMessageFields8 cert d zeroDigest8)]
    exact h.shaped
  ctxEmpty d := by
    obtain ⟨-, -, hrom, hwf⟩ := Aiur.Circuit.System.checkContext_iff.mp h.ctx
    exact Aiur.Circuit.System.checkContext_iff.mpr
      ⟨wellFormed_rootMessageFields8 cert _ d, publicArguments_rootMessageFields8 cert _ d,
       hrom, hwf⟩

theorem rootChecksFields8B_spec {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {idx : ℕ}
    (h : rootChecksFields8B cert callableId idx = true) :
    RootChecksFields8 cert callableId idx := by
  simp only [rootChecksFields8B, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hrec, hnames⟩, hsig⟩, hshaped⟩, hctx⟩, hidx⟩ := h
  refine ⟨hrec, ?_, ?_,
    Ix.Cert.IxVMBridge.shapedCheck_of_shaped (Ix.Cert.IxVMBridge.shapedCheckFast_spec hshaped),
    ?_, hidx⟩
  · intro hmem
    rw [List.contains_eq_any_beq] at hnames
    simp only [List.any_eq_false, beq_iff_eq] at hnames
    exact hnames _ hmem rfl
  · intro target ht
    rw [show (entryMessageFields8 entry zeroDigest8).channel = entry from rfl] at ht
    rw [ht] at hsig
    exact of_decide_eq_true hsig
  · revert hctx
    cases (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system).checkContext
        (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) (rootMessageFields8 cert zeroDigest8) with
    | ok u => intro _; cases u; rfl
    | error e => intro h; cases h

/-- **Compiled `--params-entry` Package & Key-Pin to `ProgramLink` Theorem:**
connects the real `--params-entry` 8-scalar-field ABI (`(d0..d7 : Field) -> ()`, `ixvmClaimLength = 10`)
through `ProgramBridge.programLink_formalKey_result` with exact `.ixa` serialization, pure-Lean
BLAKE3 pins, fixed-table parity, and `keyChecksPinnedImported = true`. -/
theorem compiledIxVMFields8Link_of_checks
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T] ∧
    ∃ L : ProgramLink source entry key sys T entryIdx fields8Args (fun d => List.ofFn d),
      L.result = .tuple [] := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hroot
  obtain ⟨hcommit, L, hunit⟩ :=
    programLink_formalKey_result hb hex hk hsys (rootFactsFields8_of_checks (rootChecksFields8B_spec hroot))
  exact ⟨hfacts, hclaimLen, himported, hcommit, ⟨L, hunit⟩⟩

/-- **Trace-Bounded Compiler-to-PureVerify Interface (Closing C-2):**
preserves the concrete ROM (`≤ 2^39` entries), memo rows (`≤ 2^39` rows), and `checkMemo`
acceptance witness extracted by `ProgramBridge.memoFacts_of_fieldPlainBase` on the real
`--params-entry` 8-scalar-field ABI `fields8Args d8`, eliminating any need for a universal
`hDepth` hypothesis over unbounded `EvalFn` derivations. -/
def VerifiedIxVMTrace (source : Generic.Source Fp) (entry : String)
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  ∀ (d8 : Digest8) (rom : Aiur.WidthROM Fp) (rows : List (Aiur.Circuit.WeightedRow Fp))
    (wires : List (Aiur.WireValue Fp)) (output : Aiur.WireValue Fp)
    (rootMsg : Aiur.Circuit.Message Fp),
    rom.Valid →
    rom.entries.length ≤ 2 ^ 39 →
    rows.length ≤ 2 ^ 39 →
    Aiur.Circuit.Erasure.Signed cert.compiled.system ⟨entry, wires, output⟩ →
    Aiur.Optimized.Depth.erase cert.cfg rootMsg =
      Aiur.Circuit.Erasure.message cert.compiled.system ⟨entry, wires, output⟩ →
    rootMsg.channel ∉ cert.cfg.names →
    cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok () →
    Aiur.DecodesValues cert.specialized.program.enums wires (Aiur.entryValues (fields8Args d8)) →
    output.decode cert.specialized.program.enums = some (.tuple []) →
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      let d := digestWordsOfDigest8 d8
      ParamsByteListOk p ∧
      IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1

/-! ## Section 2: Unified Non-Vacuous Kernel Conclusion & Two-Run Composition -/

/-- Unified non-vacuous semantic conclusion for an accepted compiled IxVM execution on public
digest `d8 : Digest8`, covering:
- digest authentication `blake3PureWords p.claim = digestWordsOfDigest8 d8` and valid claim header;
- all four kernel claim variants (`Check`, `CheckEnv`, `Eval`, `Binding`) in BOTH self-contained
  (`claimStoreFrontier = none`, no sharded assumption needed) and sharded
  (`claimStoreFrontier = some (rt, st)`, parameterized by `ShardedLeafContract`) modes, with a
  strictly non-empty certified kernel environment (`env.consts ≠ []`, never satisfied by `Env.empty`);
- `Contains` claims (`ContainsSemantic`);
- validator `10`/`11` Merkle-authenticated non-empty `eval_root` trees (`AxiomsTreeSemantics`). -/
def IxVMCompiledConclusion (V : Type w) [Ix.Kernel.SetTheory V]
    (d8 : Digest8) : Prop :=
  let d := digestWordsOfDigest8 d8
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 ∧
    blake3PureWords p.claim = d ∧
    (Wire.parseClaimHeader p.claim).ok = true ∧
    ((let hdr := Wire.parseClaimHeader p.claim
      hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .eval ∨ hdr.kind = .binding) →
     (∀ rt st,
       claimStoreFrontier p.index d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = some (rt, st) →
       ShardedLeafContract V
         (validatorAllowsNativePrims (Wire.parseClaimHeader p.claim).validator) rt st) →
     VerifyKernelSemantic V p d ∧
     ∃ env : Ix.Kernel.Env .anon,
       env.consts ≠ [] ∧
       IxCCAiur.IxVM.Soundness.KernelModelBundle V env ∧
       Nonempty (Ix.Kernel.Model V env) ∧
       Ix.Kernel.Consistent env) ∧
    ((Wire.parseClaimHeader p.claim).kind = .contains →
     ContainsSemantic p d) ∧
    ((Wire.parseClaimHeader p.claim).kind = .check →
     ((Wire.parseClaimHeader p.claim).validator = 10 ∨
      (Wire.parseClaimHeader p.claim).validator = 11) →
     ClaimBytesSelfContained p.claim →
     CheckEvalAssumedSemantic V p d) ∧
    ((Wire.parseClaimHeader p.claim).kind = .checkEnv →
     ((Wire.parseClaimHeader p.claim).validator = 10 ∨
      (Wire.parseClaimHeader p.claim).validator = 11) →
     ClaimBytesSelfContained p.claim →
     CheckEnvEvalAssumedSemantic V p d)

/-- Derive `IxVMCompiledConclusion V d8` directly from `ParamsByteListOk p` and
`IxCCAiur.IxVM.verify p d.w0..d.w7 = 1`. -/
theorem ixvmCompiledConclusion_of_verify_eq_one (V : Type w) [Ix.Kernel.SetTheory V]
    {p : IxCCAiur.IxVM.VerifyParams} {d8 : Digest8}
    (hOk : ParamsByteListOk p)
    (hv : IxCCAiur.IxVM.verify p
      (digestWordsOfDigest8 d8).w0 (digestWordsOfDigest8 d8).w1
      (digestWordsOfDigest8 d8).w2 (digestWordsOfDigest8 d8).w3
      (digestWordsOfDigest8 d8).w4 (digestWordsOfDigest8 d8).w5
      (digestWordsOfDigest8 d8).w6 (digestWordsOfDigest8 d8).w7 = 1) :
    IxVMCompiledConclusion V d8 := by
  unfold IxVMCompiledConclusion
  dsimp only
  generalize digestWordsOfDigest8 d8 = d at hv ⊢
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    have hread : ∃ bs, p.index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ = some bs ∧
        (Wire.parseClaimHeader bs).ok = true := by
      have hv' : verifyClaimStore p.index w0 w1 w2 w3 w4 w5 w6 w7 = 1 := hv
      unfold verifyClaimStore at hv'
      cases hrc : p.index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ with
      | none => rw [hrc] at hv'; exact False.elim (Nat.zero_ne_one hv')
      | some bs =>
        rw [hrc] at hv'; dsimp only at hv'
        cases hok : (Wire.parseClaimHeader bs).ok with
        | false => rw [hok] at hv'; exact False.elim (Nat.zero_ne_one hv')
        | true => exact ⟨bs, rfl, hok⟩
    obtain ⟨bs, hrc, hok⟩ := hread
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    refine ⟨p, hOk, hv, hhash, hok, ?_, ?_, ?_, ?_⟩
    · intro hKind hSharded
      have hSem := verify_kernel_semantic V hv hKind hSharded
      obtain ⟨_, env, hNe, hB, hMod, hCons⟩ := verifyKernelSemantic_nonempty_env hSem
      exact ⟨hSem, env, hNe, hB, hMod, hCons⟩
    · intro hCont
      exact verify_contains_semantic hv hCont
    · intro hChk hVal hSC
      exact verify_check_v10_11_selfContained_semantic V hv hChk hVal hSC
    · intro hChkE hVal hSC
      exact verify_checkEnv_v10_11_selfContained_semantic V hv hChkE hVal hSC

/-- Two-run (Binding + Typing) semantic conclusion for compiled IxVM: combines an accepted
`Binding` execution on `dB` and an accepted typing execution on `dA` into BOTH individual
non-vacuous conclusions AND, whenever `pB` is a byte-valid `Binding` claim and `pA` is a
byte-valid self-contained `Check` claim sharing `bindingAddr`, the composed `PrimEqnEnv` +
`EnvExt` transport + authenticated role-table agreement (or concrete run-hashed BLAKE3
role-table collision). -/
def IxVMTwoRunConclusion (V : Type w) [Ix.Kernel.SetTheory V]
    (dA dB : Digest8) : Prop :=
  IxVMCompiledConclusion V dB ∧
  IxVMCompiledConclusion V dA ∧
  ∀ (pB pA : IxCCAiur.IxVM.VerifyParams),
    let dBw := digestWordsOfDigest8 dB
    let dAw := digestWordsOfDigest8 dA
    ParamsByteListOk pB →
    ParamsByteListOk pA →
    IxCCAiur.IxVM.verify pB dBw.w0 dBw.w1 dBw.w2 dBw.w3 dBw.w4 dBw.w5 dBw.w6 dBw.w7 = 1 →
    IxCCAiur.IxVM.verify pA dAw.w0 dAw.w1 dAw.w2 dAw.w3 dAw.w4 dAw.w5 dAw.w6 dAw.w7 = 1 →
    (Wire.parseClaimHeader pB.claim).kind = .binding →
    (Wire.parseClaimHeader pA.claim).kind = .check →
    ClaimBytesSelfContained pA.claim →
    (parseAddrWords (parseAddrWords (Wire.parseClaimHeader pB.claim).rest).rest).addr =
      (parseClaimContext (Wire.parseClaimHeader pA.claim).rest).bindingAddr →
    let bindAddr := (parseClaimContext (Wire.parseClaimHeader pA.claim).rest).bindingAddr
    let targetAddr := (parseAddrWords (parseClaimContext (Wire.parseClaimHeader pA.claim).rest).rest).addr
    BindingSemantic V pB dBw ∧
    CheckSelfContainedSemantic V pA dAw ∧
    (GenuineRoleTableCollisionAt pB pA bindAddr ∨
      ∃ (rt : WRoleTable) (envB envT : Ix.Kernel.Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pA bindAddr rt ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        (∀ pe : Ix.Kernel.PrimEnable, Ix.Kernel.PrimEnableValid pe envB) ∧
        (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExt envB X →
          ∀ pe : Ix.Kernel.PrimEnable, Ix.Kernel.PrimEnableValid pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (Ix.Kernel.Model V envT) ∧
        Ix.Kernel.Consistent envT ∧
        VerifySemantics.SeedStoredInEnv rt pA envT targetAddr)

/-- Compose any two accepted compiled IxVM runs (`dB` and `dA`) into `IxVMTwoRunConclusion`. -/
theorem ixvmTwoRunConclusion_of_conclusions (V : Type w) [Ix.Kernel.SetTheory V]
    {dA dB : Digest8}
    (hB : IxVMCompiledConclusion V dB) (hA : IxVMCompiledConclusion V dA) :
    IxVMTwoRunConclusion V dA dB := by
  refine ⟨hB, hA, fun pB pA hOkB hOkA hvB hvA hkB hkA hSC hBindEq => ?_⟩
  have hComp := verify_binding_and_check_composed_runHashed V hOkB hOkA hvB hkB hvA hkA hSC hBindEq
  refine ⟨hComp.1, hComp.2.1, ?_⟩
  rcases hComp.2.2 with hCol | ⟨rt, _, _, envB, envT, authB, authT, roles, eqns, shapes,
    primEqns, _, enabled, extend, _, modelB, consistentB, modelT, consistentT, _, _, _, _, seed⟩
  · exact Or.inl hCol
  · exact Or.inr ⟨rt, envB, envT, authB, authT, roles, eqns, shapes, primEqns,
      fun pe => (enabled pe).1, extend, modelB, consistentB, modelT, consistentT, seed⟩

/-- **Concrete `VSet.{u}` `no-False` Corollary on `IxVMCompiledConclusion` (pure 3-way run-hashed
collision, ZERO `ModelAdviceRemapsAddr`):**
whenever `IxVMCompiledConclusion VSet.{u} d8` holds for a self-contained `Check` reference claim
asserting `False` (`IsRefFalseConst rt refConstBytes falseAddr`), the witness `p` witnesses a
concrete run-hashed BLAKE3 collision on `p.claim`, `p.roles`, or `p.consts` / `BlockProjImageIn p`
(for arbitrary `p.advice`). -/
theorem ixvmCompiledConclusion_check_no_False_VSet.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {d8 : Digest8} {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : DigestWords}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      digestWordsOfDigest8 d8)
    (hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d8)
    (hKind : (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxonWire.parseWRoleTableExact (Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddrWords (parseClaimContext (Wire.parseClaimHeader
        (Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      ParamsByteListOk p ∧
      IxCCAiur.IxVM.verify p (digestWordsOfDigest8 d8).w0 (digestWordsOfDigest8 d8).w1
        (digestWordsOfDigest8 d8).w2 (digestWordsOfDigest8 d8).w3
        (digestWordsOfDigest8 d8).w4 (digestWordsOfDigest8 d8).w5
        (digestWordsOfDigest8 d8).w6 (digestWordsOfDigest8 d8).w7 = 1 ∧
      (ClaimBytesCollision p refClaim ∨
       RoleTableBytesCollision p
         (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       ConstBytesCollision p refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨p, hOk, hv, _⟩ := hConc
  exact ⟨p, hOk, hv,
    @verify_check_no_False_runHashed_anyAdvice.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
      (digestWordsOfDigest8 d8).w0 (digestWordsOfDigest8 d8).w1
      (digestWordsOfDigest8 d8).w2 (digestWordsOfDigest8 d8).w3
      (digestWordsOfDigest8 d8).w4 (digestWordsOfDigest8 d8).w5
      (digestWordsOfDigest8 d8).w6 (digestWordsOfDigest8 d8).w7
      refClaim refRoleBytes refConstBytes rt falseAddr
      hv hOk hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

/-! ## Section 3: Probabilistic Single-Run, Two-Run & `.ixa` Package/VK Pinning Headlines -/

/-- A batch accepted in the random-oracle experiment under the key's Aiur profile and batch
policy (`batchPolicyOk`), matching `Ix.Cert.IxVMBridge.AcceptedIn` definitionally. -/
def AcceptedBatchIn (key : Key) (l : Log ByteAns)
    (d : Digest) (o : ByteArray × ByteArray × ByteArray) : Prop :=
  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
    (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true) ∧
  Pinned.batchPolicyOk key o.2.1 o.2.2 = true

private theorem facts_of_accepted_batch {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    Pinned.messagesOk key pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    CertiFri.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [Pinned.batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := CertiFri.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    have := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, batchClaimsFp_eq, hcl]
    simp [hcc]

/-- Lift a CertiFRI base-field statement (`BatchStatementHoldsFieldPlainBase`) through
`ProgramBridge.consumerOf_fieldPlainBase` and `VerifiedIxVMProgram` directly into
`IxVMCompiledConclusion V d`, with ZERO deterministic `CompiledLeafCircuitWitness.extract`. -/
theorem compiledIxVMConclusion_of_fieldPlainBase (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    (hProg : VerifiedIxVMProgram source entry)
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest}
    {T : CertiFri.Exec.Stark.FixedTrace Goldilocks} {entryIdx : Nat}
    (L : ProgramLink source entry key sys T entryIdx (fun d => [digest8Value d]) (fun d => List.ofFn d))
    (hUnit : L.result = .tuple [])
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest} {d : Digest8}
    (hS : CertiFri.Exec.Stark.BatchStatementHoldsFieldPlainBase
      CertiFri.P3.GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hm : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hr : Pinned.batchRowsOk key pre = true)
    (hh : ∀ q ∈ CertiFri.Exec.Stark.shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ (q.2.1.logDegrees.getD q.2.2.2 0) = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (ht : ∀ q ∈ CertiFri.Exec.Stark.shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity Goldilocks)
    (hl : CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hc : batchClaimsFp pre = [claimFp entryIdx d]) :
    IxVMCompiledConclusion V d := by
  obtain ⟨_, _, value, heap, _, _, _, _, hevalB, hrep⟩ :=
    evalFnBounded_of_fieldPlainBase L hS hm hr hh ht hl hc
  rw [hUnit] at hrep
  cases hrep
  rename_i hnil
  cases hnil
  obtain ⟨p, hOk, hv⟩ := hProg d heap hevalB.toEvalFn
  exact ixvmCompiledConclusion_of_verify_eq_one V hOk hv

/-- **End-to-End Probabilistic Single-Run Compiled IxVM Soundness (with `.ixa` + VK Pinning):**
from runnable compilation, root, `.ixa` package-pin, and consumer key checks (`ixvmClaimLength = 10`)
together with CertiFRI pinned-keyed soundness, bounds the adversary's probability of producing
an accepted proof for `d` without `IxVMCompiledConclusion V d` by `min 1 (tightBound ...)`. -/
theorem compiled_ixvm_package_single_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    (hProg : VerifiedIxVMProgram source entry)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : CertiFri.Exec.Stark.fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨hfacts, hclaimLen, himported, hcommit, L, hUnit⟩ :=
    compiledIxVMLink_of_checks hb hex hk hsys hdec hfixed hroot hpin
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ := facts_of_accepted_batch hsys hcommit hdecK hfixedOk hacc hpol
  exact hnot (compiledIxVMConclusion_of_fieldPlainBase V hProg L hUnit
    hS hm hr hh ht hl (hcl entryIdx d hc))

/-- **End-to-End Probabilistic Two-Run Compiled IxVM Soundness (with `.ixa` + VK Pinning):**
from runnable compilation, root, `.ixa` package-pin, and consumer key checks (`ixvmClaimLength = 10`)
together with CertiFRI pinned-keyed soundness and `TwoRun.prob_twoBatch_le`, bounds the
adversary's probability of producing accepted proofs for `(dB, dA)` without
`IxVMTwoRunConclusion V dA dB` by the two-run tight Johnson bound. -/
theorem compiled_ixvm_package_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    (hProg : VerifiedIxVMProgram source entry)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  obtain ⟨hfacts, hclaimLen, himported, hcommit, L, hUnit⟩ :=
    compiledIxVMLink_of_checks hb hex hk hsys hdec hfixed hroot hpin
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (Pinned.aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        Goldilocks.toZMod (Pinned.aiurProfile key).bounds)
      (fun Q W => min 1 (tightBound (Pinned.aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables))
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (Pinned.aiurProfile key).bounds.shards)
        ((Pinned.aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (Pinned.aiurProfile key).bounds.toBounds 32) Q W))
      (fun A' adv' Q' W' hQ' hW' output =>
        le_min (prob_le_one _ _ _) (hbound A' adv' Q' W' hQ' hW' output))
      adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := facts_of_accepted_batch hsys hcommit hdecK hfixedOk haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := facts_of_accepted_batch hsys hcommit hdecK hfixedOk haccA hpolA
  have eB := compiledIxVMConclusion_of_fieldPlainBase V hProg L hUnit
    sB mB rB hhB htB lB (cB entryIdx dB hcB)
  have eA := compiledIxVMConclusion_of_fieldPlainBase V hProg L hUnit
    sA mA rA hhA htA lA (cA entryIdx dA hcA)
  exact hnot (ixvmTwoRunConclusion_of_conclusions V eB eA)

/-- Lift a single-entry `Aiur.Modules.Prepared prog` (`prepared.entries = [entry]`) directly into
`compiled_ixvm_package_two_run_soundness` together with its `Aiur.Optimized.ModulesArtifact prepared`
(via `ModulesBridge.CompiledCertOf.toModulesArtifact`). -/
theorem compiled_ixvm_modules_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {prog : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared prog)
    {entry : String} (hentries : prepared.entries = [entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source entry id}
    (hProg : VerifiedIxVMProgram prepared.environment.source entry)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf prepared.environment.source entry groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact prepared hentries⟩,
    compiled_ixvm_package_two_run_soundness V hProg hb hex hk hsys hdec hkey hbase hplain hfixed
      hroot hpin hT hbl hqn hqpow s₀⟩

/-! ### Section 3b: Trace-Bounded `--params-entry` 8-Scalar-Field Probabilistic Headlines (H-1 & C-2) -/

/-- Lift CertiFRI's base-field statement (`BatchStatementHoldsFieldPlainBase`) directly through
`ProgramBridge.memoFacts_of_fieldPlainBase` and `VerifiedIxVMTrace` into
`IxVMCompiledConclusion V d` — preserving concrete `(rom, rows, ≤ 2^39)` trace bounds (no `.toEvalFn`). -/
theorem compiledIxVMConclusion_of_fieldPlainBase_trace (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest}
    {T : CertiFri.Exec.Stark.FixedTrace Goldilocks} {entryIdx : Nat}
    (L : ProgramLink source entry key sys T entryIdx fields8Args (fun d => List.ofFn d))
    (hTrace : VerifiedIxVMTrace source entry L.cert)
    (hUnit : L.result = .tuple [])
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest} {d : Digest8}
    (hS : CertiFri.Exec.Stark.BatchStatementHoldsFieldPlainBase
      CertiFri.P3.GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hm : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hr : Pinned.batchRowsOk key pre = true)
    (hh : ∀ q ∈ CertiFri.Exec.Stark.shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ (q.2.1.logDegrees.getD q.2.2.2 0) = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (ht : ∀ q ∈ CertiFri.Exec.Stark.shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity Goldilocks)
    (hl : CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hc : batchClaimsFp pre = [claimFp entryIdx d]) :
    IxVMCompiledConclusion V d := by
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    memoFacts_of_fieldPlainBase L hS hm hr hh ht hl hc
  have hdec : L.output.decode L.cert.specialized.program.enums = some (.tuple []) :=
    hUnit ▸ L.decoded
  obtain ⟨p, hOk, hv⟩ := hTrace d rom rows (L.wiresOf d) L.output (L.rootOf d)
    hvalid hromLen hrowsLen (L.signed d) (L.rooted d) (L.outside d) hmemo (L.arguments d) hdec
  exact ixvmCompiledConclusion_of_verify_eq_one V hOk hv

/-- **End-to-End Probabilistic Single-Run `--params-entry` Compiled IxVM Soundness (H-1 & C-2):**
uses the real `--params-entry` 8-scalar-field ABI (`rootChecksFields8B`, `ixvmClaimLength = 10`)
and trace-bounded `VerifiedIxVMTrace` (no `hDepth`, no `hEntryTransfer`). -/
theorem compiled_ixvm_params_entry_single_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hTrace : VerifiedIxVMTrace source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : CertiFri.Exec.Stark.fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hroot
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hcommit, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'; cases hfm'
  have hsem := Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines P.refines hsys
  let R := rootFactsFields8_of_checks (rootChecksFields8B_spec hroot)
  let L : ProgramLink source entry key sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
      entryIdx fields8Args (fun d => List.ofFn d) :=
    { id := id
      cert := cert
      callableId := callableIndexOf (certBytecodeOf cert ex)
      idOk := hidOk
      fixedMaps := fm
      romWidths := romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
      names := P.names
      romNodup := P.romNodup
      romWidthsLt := P.romWidthsLt
      memWidth := P.memWidth
      enables := P.enables
      keyRom := P.keyRom
      sem := by
        unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
          Ix.Cert.IxVMBridge.loweredExprVal
        unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
          Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
        exact hsem
      fixedSem := by
        unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
        unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
          Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
        exact hfix
      romLanes := P.romLanes
      rootOf := R.rootOf
      wiresOf := R.wiresOf
      output := R.output
      result := R.result
      signed := R.signed
      rooted := R.rooted
      outside := R.outside
      arguments := R.arguments
      decoded := R.decoded
      rootEncode := R.rootEncode
      shaped := R.shaped
      ctxEmpty := R.ctxEmpty }
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ := facts_of_accepted_batch hsys hcommit hdecK hfixedOk hacc hpol
  exact hnot (compiledIxVMConclusion_of_fieldPlainBase_trace V L hTrace rfl
    hS hm hr hh ht hl (hcl entryIdx d hc))

/-- **End-to-End Probabilistic Two-Run `--params-entry` Compiled IxVM Soundness (H-1 & C-2):**
uses the real `--params-entry` 8-scalar-field ABI (`rootChecksFields8B`, `ixvmClaimLength = 10`)
and trace-bounded `VerifiedIxVMTrace` (no `hDepth`, no `hEntryTransfer`). -/
theorem compiled_ixvm_params_entry_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hTrace : VerifiedIxVMTrace source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hroot
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hcommit, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'; cases hfm'
  have hsem := Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines P.refines hsys
  let R := rootFactsFields8_of_checks (rootChecksFields8B_spec hroot)
  let L : ProgramLink source entry key sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
      entryIdx fields8Args (fun d => List.ofFn d) :=
    { id := id
      cert := cert
      callableId := callableIndexOf (certBytecodeOf cert ex)
      idOk := hidOk
      fixedMaps := fm
      romWidths := romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
      names := P.names
      romNodup := P.romNodup
      romWidthsLt := P.romWidthsLt
      memWidth := P.memWidth
      enables := P.enables
      keyRom := P.keyRom
      sem := by
        unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
          Ix.Cert.IxVMBridge.loweredExprVal
        unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
          Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
        exact hsem
      fixedSem := by
        unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
        unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
          Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
        exact hfix
      romLanes := P.romLanes
      rootOf := R.rootOf
      wiresOf := R.wiresOf
      output := R.output
      result := R.result
      signed := R.signed
      rooted := R.rooted
      outside := R.outside
      arguments := R.arguments
      decoded := R.decoded
      rootEncode := R.rootEncode
      shaped := R.shaped
      ctxEmpty := R.ctxEmpty }
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (Pinned.aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        Goldilocks.toZMod (Pinned.aiurProfile key).bounds)
      (fun Q W => min 1 (tightBound (Pinned.aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables))
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (Pinned.aiurProfile key).bounds.shards)
        ((Pinned.aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (Pinned.aiurProfile key).bounds.toBounds 32) Q W))
      (fun A' adv' Q' W' hQ' hW' output =>
        le_min (prob_le_one _ _ _) (hbound A' adv' Q' W' hQ' hW' output))
      adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := facts_of_accepted_batch hsys hcommit hdecK hfixedOk haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := facts_of_accepted_batch hsys hcommit hdecK hfixedOk haccA hpolA
  have eB := compiledIxVMConclusion_of_fieldPlainBase_trace V L hTrace rfl
    sB mB rB hhB htB lB (cB entryIdx dB hcB)
  have eA := compiledIxVMConclusion_of_fieldPlainBase_trace V L hTrace rfl
    sA mA rA hhA htA lA (cA entryIdx dA hcA)
  exact hnot (ixvmTwoRunConclusion_of_conclusions V eB eA)

/-- Lift a single-entry `Aiur.Modules.Prepared prog` (`prepared.entries = [entry]`) with
`VerifiedIxVMTrace` directly into `compiled_ixvm_params_entry_two_run_soundness` + `ModulesArtifact`. -/
theorem compiled_ixvm_params_entry_modules_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {prog : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared prog)
    {entry : String} (hentries : prepared.entries = [entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source entry id}
    (hTrace : VerifiedIxVMTrace prepared.environment.source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf prepared.environment.source entry groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact prepared hentries⟩,
    compiled_ixvm_params_entry_two_run_soundness V hTrace hb hex hk hsys hdec hkey hbase hplain
      hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-! ## Section 4: Concrete Non-Vacuity & Fixture Controls -/

-- Concrete positive & negative `IxCCAiur.IxVM.verify` fixture control: a `Contains` claim
-- accepted at its true BLAKE3 digest and rejected when the claimed digest word is mutated.
private def fixtureContainsLeaf : Wire.ByteList :=
  Wire.byteListOfUInt8List [1, 2, 3, 4]

private def fixtureContainsLeafAddr : DigestWords :=
  blake3PureWords fixtureContainsLeaf

private def fixtureContainsTreeBytes : Wire.ByteList :=
  Wire.byteListAppend (Wire.byteListOfNatList [226, 0])
    (digestWordsToByteList fixtureContainsLeafAddr)

private def fixtureContainsTreeAddr : DigestWords :=
  hashLeaf33Pure fixtureContainsLeafAddr

private def fixtureContainsClaim : Wire.ByteList :=
  Wire.byteListAppend (Wire.byteListOfNatList [231, 4, 0])
    (Wire.byteListAppend (digestWordsToByteList fixtureContainsTreeAddr)
      (digestWordsToByteList fixtureContainsLeafAddr))

private def fixtureContainsDigest : DigestWords :=
  blake3PureWords fixtureContainsClaim

private def fixtureContainsParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := fixtureContainsClaim
    consts := []
    blobs := []
    roles := []
    trees := [(fixtureContainsTreeAddr, fixtureContainsTreeBytes)]
    hints := []
    advice := [] }

#guard IxCCAiur.IxVM.verify fixtureContainsParams
  fixtureContainsDigest.w0 fixtureContainsDigest.w1 fixtureContainsDigest.w2 fixtureContainsDigest.w3
  fixtureContainsDigest.w4 fixtureContainsDigest.w5 fixtureContainsDigest.w6 fixtureContainsDigest.w7 == 1

#guard IxCCAiur.IxVM.verify fixtureContainsParams
  (fixtureContainsDigest.w0 + 1) fixtureContainsDigest.w1 fixtureContainsDigest.w2 fixtureContainsDigest.w3
  fixtureContainsDigest.w4 fixtureContainsDigest.w5 fixtureContainsDigest.w6 fixtureContainsDigest.w7 == 0

/-! ## Section 5: Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmCompiledConclusion_of_verify_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmCompiledConclusion_of_verify_eq_one

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmTwoRunConclusion_of_conclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmTwoRunConclusion_of_conclusions

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiledIxVMConclusion_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMConclusion_of_fieldPlainBase

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_single_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_two_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_modules_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_modules_two_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiledIxVMFields8Link_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMFields8Link_of_checks

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmCompiledConclusion_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmCompiledConclusion_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiledIxVMConclusion_of_fieldPlainBase_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMConclusion_of_fieldPlainBase_trace

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_params_entry_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_params_entry_single_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_params_entry_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_params_entry_two_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_params_entry_modules_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_params_entry_modules_two_run_soundness

end IxCCAiur.IxVM.CompiledChain

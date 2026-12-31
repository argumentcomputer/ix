import Ix.Cert.IxVMBridge.LinkFormalKey
import Ix.Cert.IxVMBridge.RootCheck

set_option autoImplicit false

/-! # The root message of `verify_claim(d)`

`RootFacts cert callableId idx` asks, for every digest `d`, for a root message of the depth system
with the facts the circuit statement and the lowered system need. This file builds it from the
message `verify_claim(d)` of the compiled system, `rootMessage cert d`, and five checks on the
certificate, each evaluated at the zero digest (`RootChecks`):

* `verify_claim` is not a recursive chip of the depth configuration, so `Depth.erase` is the
  identity on its messages;
* its name is not a name of the depth pass's range chips;
* the message at the zero digest has the signature of the compiled system's `verify_claim`;
* `Shaped.check` and the context check accept the root at the zero digest;
* the entry's callable number is `idx`.

Every fact holds for every digest because the messages differ only in their words: their
channel and their shapes (`messageShape`) do not depend on `d`, the shape and signature checks
read only those, and a tuple of field words decodes whatever its words are (`decode_fieldTuple`).
-/

namespace Ix.Cert.IxVMBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling (trimZeros)
open Aiur.Tiling.Bridge (encode Shaped)
open Aiur.Tiling.Grouped (allChips)
open Ix.Cert.MultiStark (Fp)
open IxVM.Refinement (digestValue)

/-! ## The root message -/

theorem rootMessage_channel {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (d : Digest16) : (rootMessage cert d).channel = IxVM_A.entry := by
  unfold rootMessage Erasure.message
  split <;> rfl

theorem messageShape_entryMessage (d d' : Digest16) :
    Erasure.messageShape (entryMessage d) = Erasure.messageShape (entryMessage d') := by
  simp [Erasure.messageShape, entryMessage, Erasure.shape, digestWire]

theorem messageShape_rootMessage {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (d d' : Digest16) :
    Erasure.messageShape (rootMessage cert d) = Erasure.messageShape (rootMessage cert d') := by
  simp only [rootMessage, Erasure.message, entryMessage]
  by_cases h : Erasure.dynamic cert.compiled.system IxVM_A.entry = true <;>
    simp [h, Erasure.messageShape, Erasure.flatten, Erasure.shape, digestWire, Erasure.pack,
      unitWireFp]

/-- The words of the root message are the words of `d`, with no output words. -/
theorem encode_rootMessage {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (callableId : String → Nat) (d : Digest16) :
    encode callableId (rootMessage cert d) =
      (1 : Fp) :: (callableId IxVM_A.entry : Fp) :: List.ofFn d := by
  unfold rootMessage Erasure.message
  split <;>
    simp [encode, Erasure.flatten, entryMessage, digestWire, unitWireFp, Aiur.Tiling.Bridge.CALL]

theorem wellFormed_rootMessage {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (decls : Declarations) (d : Digest16) : (rootMessage cert d).WellFormed decls := by
  unfold rootMessage Erasure.message
  split
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [Erasure.flatten, List.mem_singleton] at ha
      subst ha
      exact ⟨_, decode_fieldTuple decls ((entryMessage d).args.flatMap WireValue.words)⟩
    · exact ⟨_, decode_fieldTuple decls ((entryMessage d).result.words)⟩
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [entryMessage, List.mem_singleton] at ha
      subst ha
      exact ⟨_, by simpa [digestWire] using decode_fieldTuple decls (List.ofFn d)⟩
    · exact ⟨_, by simpa [entryMessage, unitWireFp] using decode_fieldTuple decls []⟩

theorem publicArguments_rootMessage {id : String → Except String Nat}
    (cert : IxVM_A.CompiledCert id) (decls : Declarations) (d : Digest16) :
    (rootMessage cert d).PublicArguments decls := by
  intro a ha
  unfold rootMessage Erasure.message at ha
  split at ha
  · simp only [Erasure.flatten, List.mem_singleton] at ha
    subst ha
    simpa [Erasure.pack] using pointerFree_fieldTuple decls _
  · simp only [entryMessage, List.mem_singleton] at ha
    subst ha
    exact pointerFree_fieldTuple decls 16

/-! ## The checks -/


/-- **The checks of the root message**, evaluated on the certificate at the zero digest. -/
structure RootChecks {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (callableId : String → Nat) (idx : ℕ) : Prop where
  notRecursive : cert.cfg.recursive IxVM_A.entry = false
  notRange : IxVM_A.entry ∉ cert.cfg.names
  signed : Erasure.Signed cert.compiled.system (entryMessage zeroDigest)
  shaped : Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
    callableId (rootMessage cert zeroDigest) (2 ^ 63) = true
  ctx : (Depth.system cert.cfg cert.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootMessage cert zeroDigest) = .ok ()
  entryIndex : callableId IxVM_A.entry = idx

/-- **The root-message facts from the checks.** -/
def rootFacts_of_checks {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    {callableId : String → Nat} {idx : ℕ} (h : RootChecks cert callableId idx) :
    RootFacts cert callableId idx where
  rootOf := rootMessage cert
  wiresOf d := [digestWire d]
  output := unitWireFp
  result := .tuple []
  signed d := by
    intro target ht
    show Erasure.messageShape (entryMessage d) = _
    rw [messageShape_entryMessage d zeroDigest]
    exact h.signed target ht
  rooted d := by
    unfold Depth.erase
    rw [rootMessage_channel, h.notRecursive]
    rfl
  outside d := by
    rw [rootMessage_channel]
    exact h.notRange
  arguments d := by
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    have := decode_fieldTuple cert.specialized.program.enums (List.ofFn d)
    simp only [List.length_ofFn] at this
    rw [show digestWire d = ⟨fieldTupleTy 16, List.ofFn d⟩ from rfl, this]
    simp [digestValue, Value.mapAddress]
  decoded := by
    simpa [unitWireFp] using decode_fieldTuple cert.specialized.program.enums []
  rootEncode d := by
    rw [encode_rootMessage, h.entryIndex]
    rfl
  shaped d := by
    rw [shaped_congr (rootMessage_channel cert d |>.trans (rootMessage_channel cert zeroDigest).symm)
      (messageShape_rootMessage cert d zeroDigest)]
    exact h.shaped
  ctxEmpty d := by
    obtain ⟨-, -, hrom, hwf⟩ := System.checkContext_iff.mp h.ctx
    exact System.checkContext_iff.mpr ⟨wellFormed_rootMessage cert _ d,
      publicArguments_rootMessage cert _ d, hrom, hwf⟩

theorem rootChecksB_spec {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    {callableId : String → Nat} {idx : ℕ} (h : rootChecksB cert callableId idx = true) :
    RootChecks cert callableId idx := by
  simp only [rootChecksB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hrec, hnames⟩, hsig⟩, hshaped⟩, hctx⟩, hidx⟩ := h
  refine ⟨hrec, ?_, ?_, shapedCheck_of_shaped (shapedCheckFast_spec hshaped), ?_, hidx⟩
  · intro hmem
    rw [List.contains_eq_any_beq] at hnames
    simp only [List.any_eq_false, beq_iff_eq] at hnames
    exact hnames _ hmem rfl
  · intro target ht
    rw [show (entryMessage zeroDigest).channel = IxVM_A.entry from rfl] at ht
    rw [ht] at hsig
    exact of_decide_eq_true hsig
  · revert hctx
    cases (Depth.system cert.cfg cert.prepared.system).checkContext (Erasure.rawROM ⟨[]⟩)
      (rootMessage cert zeroDigest) with
    | ok u => intro _; cases u; rfl
    | error e => intro h; cases h

open Ix.Cert.MultiStark.FormalKey in
/-- **The link for the Lean-computed IxVM key, from runnable checks only.** The key computed from
the certificate `buildExported` builds, with pinned system `sys`, commits to the root of the fixed traces `T` of its bytecode and satisfies
`IxVMLink key sys T entryIndex`, when the root checks (`rootChecksB`) pass on the certificate. -/
theorem ixvmLink_formalKey_of_checks {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    {ex : Aiur.Execution.Export IxVM_A.F} {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hb : buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM_A.source.exportExecution [IxVM_A.entry] = .ok ex)
    (hk : formalKeyOfCert cert ex = .ok key) (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksB cert (callableIndexOf (certBytecode cert ex)) entryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecode cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      Nonempty (IxVMLink key sys T entryIndex) :=
  ixvmLink_formalKey hb hex hk hsys (rootFacts_of_checks (rootChecksB_spec hchk))

open Ix.Cert.MultiStark.FormalKey in
/-- `ixvmLink_formalKey_of_checks` with the root checks evaluated at the callable numbering
`callableIndexFast`, the form the `root-checks` runner evaluates. -/
theorem ixvmLink_formalKey_of_fastChecks {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    {ex : Aiur.Execution.Export IxVM_A.F} {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hb : buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM_A.source.exportExecution [IxVM_A.entry] = .ok ex)
    (hk : formalKeyOfCert cert ex = .ok key) (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksB cert (callableIndexFast (certBytecode cert ex)) entryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecode cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      Nonempty (IxVMLink key sys T entryIndex) := by
  rw [callableIndexFast_eq] at hchk
  exact ixvmLink_formalKey_of_checks hb hex hk hsys hchk

end Ix.Cert.IxVMBridge

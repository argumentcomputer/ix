import Ix.Cert.IxVMBridge.LinkFormalKey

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

/-! ## Field tuples -/

/-- The type of a tuple of `n` fields. -/
abbrev fieldTupleTy (n : ℕ) : Ty := .tuple (List.replicate n .field)

theorem checkNames_fieldTuple (decls : Declarations) (n : ℕ) :
    (fieldTupleTy n).checkNames decls = .ok () := by
  have key : ∀ k, List.foldlM (fun _ a => Ty.checkNames decls a) PUnit.unit
      (List.replicate k Ty.field) = .ok () := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.foldlM_cons, Ty.checkNames]
      exact ih
  unfold fieldTupleTy
  rw [Ty.checkNames]
  simpa using key n

theorem layoutWith_fieldTuple (resolve : String → Except DeclError Layout) (n : ℕ) :
    (fieldTupleTy n).layoutWith resolve = .ok (.tuple (List.replicate n .field)) := by
  unfold fieldTupleTy
  rw [Ty.layoutWith]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.mapM_cons] at ih ⊢
    rw [Ty.layoutWith]
    revert ih
    cases h : List.mapM (Ty.layoutWith resolve) (List.replicate n Ty.field) <;>
      simp [bind, Except.bind, pure, Except.pure]

theorem layout_fieldTuple (decls : Declarations) (n : ℕ) :
    decls.layout (fieldTupleTy n) = .ok (.tuple (List.replicate n .field)) := by
  unfold Declarations.layout
  rw [checkNames_fieldTuple]
  show Declarations.expand decls (decls.length + 1) (fieldTupleTy n) = _
  rw [Declarations.expand]
  exact layoutWith_fieldTuple _ n

theorem decodeList_fields (ws : List Fp) :
    Layout.decodeList (List.replicate ws.length Layout.field) ws = some (ws.map Value.field) := by
  induction ws with
  | nil => rw [List.length_nil, List.replicate_zero, Aiur.Layout.decodeList]; rfl
  | cons w ws ih =>
    rw [List.length_cons, List.replicate_succ, Aiur.Layout.decodeList]
    simp [Aiur.Layout.width, Aiur.Layout.decode, ih]

theorem wellFormed_fields {A : Type} (decls : Declarations) (ws : List Fp) :
    (Value.tuple (ws.map Value.field) : Value Fp A).wellFormed decls = true := by
  rw [Value.wellFormed]
  simp only [List.map_map, List.all_eq_true, List.mem_map, Function.comp_apply]
  rintro _ ⟨w, -, rfl⟩
  rw [Value.wellFormed]
  rfl

theorem type_fields {A : Type} (ws : List Fp) :
    (Value.tuple (ws.map Value.field) : Value Fp A).type = fieldTupleTy ws.length := by
  rw [Value.type, List.map_map]
  unfold fieldTupleTy
  congr 1
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, Function.comp_apply, List.length_cons, List.replicate_succ, ih]
    rw [Value.type]

/-- **A tuple of field words decodes**, whatever its words are. -/
theorem decode_fieldTuple (decls : Declarations) (ws : List Fp) :
    WireValue.decode decls ⟨fieldTupleTy ws.length, ws⟩ = some (.tuple (ws.map Value.field)) := by
  unfold WireValue.decode
  simp only [layout_fieldTuple, Except.toOption]
  show (do
    let decoded ← Layout.decode (Layout.tuple (List.replicate ws.length Layout.field)) ws
    if decoded.hasType decls (fieldTupleTy ws.length) then some decoded else none) = _
  rw [Layout.decode, decodeList_fields]
  simp [Value.hasType, wellFormed_fields, bind, pure]
  exact type_fields ws

/-! ## The root message -/

/-- The argument of `verify_claim(d)`: the tuple of the eight words of `d`. -/
def digestWire (d : Digest8) : WireValue Fp := ⟨fieldTupleTy 8, List.ofFn d⟩

/-- The output of `verify_claim`: the unit tuple. -/
def unitWireFp : WireValue Fp := ⟨fieldTupleTy 0, []⟩

/-- The source message of `verify_claim(d)`. -/
def entryMessage (d : Digest8) : Message Fp := ⟨IxVM.entry, [digestWire d], unitWireFp⟩

/-- The root message of `verify_claim(d)`: its message in the compiled system. -/
def rootMessage {id : String → Except String Nat} (cert : IxVM.CompiledCert id) (d : Digest8) :
    Message Fp :=
  Erasure.message cert.compiled.system (entryMessage d)

theorem rootMessage_channel {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (d : Digest8) : (rootMessage cert d).channel = IxVM.entry := by
  unfold rootMessage Erasure.message
  split <;> rfl

theorem messageShape_entryMessage (d d' : Digest8) :
    Erasure.messageShape (entryMessage d) = Erasure.messageShape (entryMessage d') := by
  simp [Erasure.messageShape, entryMessage, Erasure.shape, digestWire]

theorem messageShape_rootMessage {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (d d' : Digest8) :
    Erasure.messageShape (rootMessage cert d) = Erasure.messageShape (rootMessage cert d') := by
  simp only [rootMessage, Erasure.message, entryMessage]
  by_cases h : Erasure.dynamic cert.compiled.system IxVM.entry = true <;>
    simp [h, Erasure.messageShape, Erasure.flatten, Erasure.shape, digestWire, Erasure.pack,
      unitWireFp]

/-- The words of the root message are the words of `d`, with no output words. -/
theorem encode_rootMessage {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (callableId : String → Nat) (d : Digest8) :
    encode callableId (rootMessage cert d) =
      (1 : Fp) :: (callableId IxVM.entry : Fp) :: List.ofFn d := by
  unfold rootMessage Erasure.message
  split <;>
    simp [encode, Erasure.flatten, entryMessage, digestWire, unitWireFp, Aiur.Tiling.Bridge.CALL]

theorem shaped_congr {source : Circuit.System Fp} {chips : List (Chip Fp)}
    {idOf : String → Nat} {r r' : Message Fp} {bound : ℕ} (hc : r.channel = r'.channel)
    (hs : Erasure.messageShape r = Erasure.messageShape r') :
    Shaped.check source chips idOf r bound = Shaped.check source chips idOf r' bound := by
  unfold Shaped.check Aiur.Tiling.Bridge.channels
  rw [hc, hs]

theorem wellFormed_rootMessage {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (decls : Declarations) (d : Digest8) : (rootMessage cert d).WellFormed decls := by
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

theorem pointerFree_fieldTuple (decls : Declarations) (n : ℕ) :
    (fieldTupleTy n).pointerFree decls = true := by
  unfold Ty.pointerFree
  rw [layout_fieldTuple]
  simp only
  rw [Layout.pointerFree]
  simp only [List.map_replicate, List.all_eq_true, List.mem_replicate]
  rintro _ ⟨-, rfl⟩
  rw [Layout.pointerFree]
  rfl

theorem publicArguments_rootMessage {id : String → Except String Nat}
    (cert : IxVM.CompiledCert id) (decls : Declarations) (d : Digest8) :
    (rootMessage cert d).PublicArguments decls := by
  intro a ha
  unfold rootMessage Erasure.message at ha
  split at ha
  · simp only [Erasure.flatten, List.mem_singleton] at ha
    subst ha
    simpa [Erasure.pack] using pointerFree_fieldTuple decls _
  · simp only [entryMessage, List.mem_singleton] at ha
    subst ha
    exact pointerFree_fieldTuple decls 8

/-! ## The checks -/

/-- The zero digest. -/
def zeroDigest : Digest8 := fun _ => 0

/-- **The checks of the root message**, evaluated on the certificate at the zero digest. -/
structure RootChecks {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (callableId : String → Nat) (idx : ℕ) : Prop where
  notRecursive : cert.cfg.recursive IxVM.entry = false
  notRange : IxVM.entry ∉ cert.cfg.names
  signed : Erasure.Signed cert.compiled.system (entryMessage zeroDigest)
  shaped : Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
    callableId (rootMessage cert zeroDigest) (2 ^ 63) = true
  ctx : (Depth.system cert.cfg cert.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootMessage cert zeroDigest) = .ok ()
  entryIndex : callableId IxVM.entry = idx

/-- **The root-message facts from the checks.** -/
def rootFacts_of_checks {id : String → Except String Nat} {cert : IxVM.CompiledCert id}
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
    rw [show digestWire d = ⟨fieldTupleTy 8, List.ofFn d⟩ from rfl, this]
    simp [digestValue, entryValues, Value.mapAddress, List.map_ofFn, Function.comp_def]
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

/-- **The checks of the root message, as one runnable test.** -/
def rootChecksB {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (callableId : String → Nat) (idx : ℕ) : Bool :=
  !cert.cfg.recursive IxVM.entry &&
    !cert.cfg.names.contains IxVM.entry &&
    (match cert.compiled.system.findChip? IxVM.entry with
      | some target =>
        decide (Erasure.messageShape (entryMessage zeroDigest) = Erasure.signature target)
      | none => true) &&
    Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      (rootMessage cert zeroDigest) (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) (rootMessage cert zeroDigest) with
      | .ok () => true
      | .error _ => false) &&
    callableId IxVM.entry == idx

theorem rootChecksB_spec {id : String → Except String Nat} {cert : IxVM.CompiledCert id}
    {callableId : String → Nat} {idx : ℕ} (h : rootChecksB cert callableId idx = true) :
    RootChecks cert callableId idx := by
  simp only [rootChecksB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hrec, hnames⟩, hsig⟩, hshaped⟩, hctx⟩, hidx⟩ := h
  refine ⟨hrec, ?_, ?_, hshaped, ?_, hidx⟩
  · intro hmem
    rw [List.contains_eq_any_beq] at hnames
    simp only [List.any_eq_false, beq_iff_eq] at hnames
    exact hnames _ hmem rfl
  · intro target ht
    rw [show (entryMessage zeroDigest).channel = IxVM.entry from rfl] at ht
    rw [ht] at hsig
    exact of_decide_eq_true hsig
  · revert hctx
    cases (Depth.system cert.cfg cert.prepared.system).checkContext (Erasure.rawROM ⟨[]⟩)
      (rootMessage cert zeroDigest) with
    | ok u => intro _; cases u; rfl
    | error e => intro h; cases h

open Ix.Cert.MultiStark.FormalKey in
/-- **The link for the Lean-computed IxVM key, from runnable checks only.** The key computed from
the certificate `buildExported` builds, with pinned system `sys` and a fixed-trace commitment,
commits to the root of the fixed traces `T` of its bytecode and satisfies
`IxVMLink key sys T entryIndex`, when the root checks (`rootChecksB`) pass on the certificate. -/
theorem ixvmLink_formalKey_of_checks {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : IxVM.CompiledCert id}
    {ex : Aiur.Execution.Export IxVM.F} {key : CertiFri.P3.Wire.Key}
    {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
    (hb : buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM.source.exportExecution [IxVM.entry] = .ok ex)
    (hk : formalKeyOfCert cert ex = .ok key) (hsys : key.toPinnedSystem = some sys)
    (hc : key.preprocessedCommit.isSome = true)
    (hchk : rootChecksB cert (callableIndexOf (certBytecode cert ex)) entryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecode cert ex)).fixedTables
    key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T] ∧
      Nonempty (IxVMLink key sys T entryIndex) :=
  ixvmLink_formalKey hb hex hk hsys hc (rootFacts_of_checks (rootChecksB_spec hchk))

end Ix.Cert.IxVMBridge

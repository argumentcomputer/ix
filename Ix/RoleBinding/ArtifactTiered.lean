module

public import Ix.RoleBinding.Artifact
public import IxCK.Kernel.Admission.UniformTier

/-! The artifact's exact binding/prelude and complete raw batch at the existing
tiered entry. Its logical part has a model; tier declarations are typed with
tier constants opaque. There is no retry of a failed logical check here. -/

@[expose] public section

namespace Ix.RoleBinding.Artifact

inductive TierError where
  | preparation (error : Error)
  | admission (error : Ix.Kernel.Admission.TierError)

instance : ToString TierError where
  toString
    | .preparation e => toString e
    | .admission e => s!"artifact tier: {e}"

/-- The admitted table must be exactly the prepared canonical binding, not
merely have an equal claimed hash. The prelude is the guarded actual input. -/
def Prepared.preludeFor (p : Prepared) (table : Ix.Kernel.RoleTable) :
    Except String (Ix.Kernel.Reader.Prelude .anon) := do
  unless table.toBytes == p.binding.bytes do
    throw "artifact tier: admitted table differs from prepared binding"
  return p.pre

def PreparedRecords.hasTier (input : PreparedRecords) : Bool :=
  input.constants.any fun (_, c) => Ix.Kernel.Admission.isTierInfo c.info

def prepareTieredFor (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (requested : Option (Array Address)) :
    Except TierError Prepared := do
  let input ← (prepareRecordsFor artifact limits requested).mapError .preparation
  let p := input.prepared
  -- partitionTier preserves each input record in one arm, in input order;
  -- tier positions are positions in this same complete ordered batch.
  let (logical, tier) := Ix.Kernel.Admission.partitionTier input.constants
  unless logical.length + tier.size == input.constants.length do
    throw (.preparation (.coverage "tier partition does not cover every input record"))
  if let some (address, dependency) := Ix.Kernel.Admission.fenceOf logical tier then
    throw (.admission (.fence address dependency))
  let (evidence, declarations) ← (Ix.Kernel.Admission.readUniform Address.admissionHash p.table p.pre
    logical p.blobs p.hints.lookup).mapError (.preparation ∘ .admission)
  (checkEvidence p.table evidence
    (declarations.map Prod.fst)).mapError .preparation
  return p

def prepareTiered (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) : Except TierError Prepared :=
  prepareTieredFor artifact limits none

def prepareTieredAt (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (order : Array Address) : Except TierError Prepared :=
  prepareTieredFor artifact limits (some order)

/-- A receipt of preparation and the actual tiered check on every original
raw record. It makes no Source-value or host assumption-root claim. -/
structure TierReceipt (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) where
  prepared : Prepared
  logical : Ix.Kernel.Env .anon
  tier : List (Ix.Kernel.Tier.TierConst .anon)
  preparedFrom : prepareTiered artifact limits = .ok prepared
  checked : Ix.Kernel.Admission.checkUniformTieredUsing prepared.preludeFor Address.admissionHash
    prepared.binding limits prepared.records prepared.blobs prepared.hints.lookup = .ok (logical, tier)

/-- `Ix.Kernel.Admission.checkUniformTieredUsing` with parallel authentication and
decoding (`checkUniformTieredUsingPar_eq`). -/
def checkUniformTieredUsingPar (prelude : Ix.Kernel.RoleTable → Except String (Ix.Kernel.Reader.Prelude .anon))
    (hash : ByteArray → Address) (binding : Ix.Kernel.Admission.Binding)
    (limits : Ix.Kernel.Admission.Limits) (records : Ix.Kernel.Admission.Records)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except Ix.Kernel.Admission.TierError (Ix.Kernel.Env .anon × List (Ix.Kernel.Tier.TierConst .anon)) := do
  let tasks := Nat.max 1 (limits.workers.getD 32)
  (Ix.Kernel.Admission.preflight limits records blobs).mapError (.entry ∘ Ix.Kernel.Admission.Error.ofBytes)
  (Ix.Kernel.Admission.uniqueKeys records blobs).mapError (.entry ∘ Ix.Kernel.Admission.Error.ofBytes)
  (Ix.RoleBinding.RecordDecoding.authenticateParallel tasks hash records blobs).mapError
    (.entry ∘ Ix.Kernel.Admission.Error.ofBytes)
  let t ← (Ix.Kernel.Admission.admitBinding hash binding).mapError (.entry ∘ .binding)
  let pre ← (prelude t).mapError (.entry ∘ .prelude)
  let constants ← (decodeWithinPar limits records).mapError (.entry ∘ Ix.Kernel.Admission.Error.ofBytes)
  Ix.Kernel.Admission.checkUniformTiered hash t pre constants blobs hint limits.fold

theorem checkUniformTieredUsingPar_eq
    (prelude : Ix.Kernel.RoleTable → Except String (Ix.Kernel.Reader.Prelude .anon))
    (hash : ByteArray → Address) (binding : Ix.Kernel.Admission.Binding)
    (limits : Ix.Kernel.Admission.Limits) (records : Ix.Kernel.Admission.Records)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint) :
    checkUniformTieredUsingPar prelude hash binding limits records blobs hint =
      Ix.Kernel.Admission.checkUniformTieredUsing prelude hash binding limits records blobs hint := by
  unfold checkUniformTieredUsingPar Ix.Kernel.Admission.checkUniformTieredUsing
  simp only [Ix.Kernel.Admission.withUniformTierBytes, Ix.RoleBinding.RecordDecoding.authenticateParallel_eq, decodeWithinPar_eq]

/-- `Ix.Kernel.Admission.checkUniformTieredUsingUnder` with parallel authentication
and decoding (`checkUniformTieredUsingUnderPar_eq`). -/
def checkUniformTieredUsingUnderPar (policy : Ix.Kernel.Cached.AxiomPolicy)
    (prelude : Ix.Kernel.RoleTable → Except String (Ix.Kernel.Reader.Prelude .anon))
    (hash : ByteArray → Address) (binding : Ix.Kernel.Admission.Binding)
    (limits : Ix.Kernel.Admission.Limits) (records : Ix.Kernel.Admission.Records)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except Ix.Kernel.Admission.TierError
      ((Ix.Kernel.Env .anon × List (Ix.Kernel.Tier.TierConst .anon)) ×
        List (Ix.Kernel.ConstantVal .anon)) := do
  let tasks := Nat.max 1 (limits.workers.getD 32)
  (Ix.Kernel.Admission.preflight limits records blobs).mapError (.entry ∘ Ix.Kernel.Admission.Error.ofBytes)
  (Ix.Kernel.Admission.uniqueKeys records blobs).mapError (.entry ∘ Ix.Kernel.Admission.Error.ofBytes)
  (Ix.RoleBinding.RecordDecoding.authenticateParallel tasks hash records blobs).mapError
    (.entry ∘ Ix.Kernel.Admission.Error.ofBytes)
  let t ← (Ix.Kernel.Admission.admitBinding hash binding).mapError (.entry ∘ .binding)
  let pre ← (prelude t).mapError (.entry ∘ .prelude)
  let constants ← (decodeWithinPar limits records).mapError (.entry ∘ Ix.Kernel.Admission.Error.ofBytes)
  Ix.Kernel.Admission.checkUniformTieredUnder policy hash t pre constants blobs hint limits.fold

theorem checkUniformTieredUsingUnderPar_eq (policy : Ix.Kernel.Cached.AxiomPolicy)
    (prelude : Ix.Kernel.RoleTable → Except String (Ix.Kernel.Reader.Prelude .anon))
    (hash : ByteArray → Address) (binding : Ix.Kernel.Admission.Binding)
    (limits : Ix.Kernel.Admission.Limits) (records : Ix.Kernel.Admission.Records)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint) :
    checkUniformTieredUsingUnderPar policy prelude hash binding limits records blobs hint =
      Ix.Kernel.Admission.checkUniformTieredUsingUnder policy prelude hash binding limits records blobs hint := by
  unfold checkUniformTieredUsingUnderPar Ix.Kernel.Admission.checkUniformTieredUsingUnder
  simp only [Ix.Kernel.Admission.withUniformTierBytes, Ix.RoleBinding.RecordDecoding.authenticateParallel_eq, decodeWithinPar_eq]

/-- Tiered preparation reusing an already-computed `PreparedRecords` (`hinput`). -/
def prepareTieredFromInput (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (requested : Option (Array Address)) (input : PreparedRecords)
    (hinput : prepareRecordsFor artifact limits requested = .ok input) :
    Except TierError { p : Prepared // prepareTieredFor artifact limits requested = .ok p } :=
  let p := input.prepared
  match hpart : Ix.Kernel.Admission.partitionTier input.constants with
  | (logical, tier) =>
    if hlen : (logical.length + tier.size == input.constants.length) = true then
      match hfence : Ix.Kernel.Admission.fenceOf logical tier with
      | some (address, dependency) => .error (.admission (.fence address dependency))
      | none =>
        match hread : Ix.Kernel.Admission.readUniform Address.admissionHash p.table p.pre
            logical p.blobs p.hints.lookup with
        | .error e => .error (.preparation (.admission e))
        | .ok (evidence, declarations) =>
          match hev : checkEvidence p.table evidence
              (declarations.map Prod.fst) with
          | .error e => .error (.preparation e)
          | .ok () =>
            have hprep : prepareTieredFor artifact limits requested = .ok p := by
              unfold prepareTieredFor
              dsimp only [p] at hread hev ⊢
              simp only [bind, Except.bind, Except.mapError, hinput, hpart, hlen, hfence,
                hread, hev, pure, Except.pure, ite_true]
            .ok ⟨p, hprep⟩
    else
      .error (.preparation (.coverage "tier partition does not cover every input record"))

def checkTieredFromInput (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (input : PreparedRecords) (hinput : prepareRecords artifact limits = .ok input)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except TierError (TierReceipt artifact limits) :=
  match prepareTieredFromInput artifact limits none input hinput with
  | .error e => .error e
  | .ok ⟨prepared, fromArtifact⟩ =>
    match prepared.admitPins pins with
    | .error e => .error (.preparation e)
    | .ok () =>
      match checkedPar : checkUniformTieredUsingPar prepared.preludeFor
          Address.admissionHash prepared.binding limits prepared.records prepared.blobs
          prepared.hints.lookup with
      | .error e => .error (.admission e)
      | .ok (logical, tier) =>
        have checked : Ix.Kernel.Admission.checkUniformTieredUsing prepared.preludeFor
            Address.admissionHash prepared.binding limits prepared.records prepared.blobs
            prepared.hints.lookup = .ok (logical, tier) := by
          rw [← checkUniformTieredUsingPar_eq]; exact checkedPar
        .ok ⟨prepared, logical, tier, fromArtifact, checked⟩

def checkTiered (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except TierError (TierReceipt artifact limits) :=
  match hpar : prepareRecordsPar artifact limits with
  | .error e => .error (.preparation e)
  | .ok input =>
    checkTieredFromInput artifact limits input (by rw [← prepareRecordsPar_eq]; exact hpar) pins

/-- Logical/tier partitioning, fence and evidence are recomputed in this
chosen order. A logical failure is terminal; there is no fallback retry. -/
structure OrderedTierReceipt (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (order : Array Address) where
  prepared : Prepared
  logical : Ix.Kernel.Env .anon
  tier : List (Ix.Kernel.Tier.TierConst .anon)
  preparedFrom : prepareTieredAt artifact limits order = .ok prepared
  checked : Ix.Kernel.Admission.checkUniformTieredUsing prepared.preludeFor Address.admissionHash
    prepared.binding limits prepared.records prepared.blobs prepared.hints.lookup = .ok (logical,tier)

def checkTieredAt (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) (order : Array Address)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except TierError (OrderedTierReceipt artifact limits order) :=
  match hpar : prepareRecordsForPar artifact limits (some order) with
  | .error e => .error (.preparation e)
  | .ok input =>
    match prepareTieredFromInput artifact limits (some order) input
        (by rw [← prepareRecordsForPar_eq]; exact hpar) with
    | .error e => .error e
    | .ok ⟨prepared, fromArtifact⟩ =>
      match prepared.admitPins pins with
      | .error e => .error (.preparation e)
      | .ok () =>
        match checkedPar : checkUniformTieredUsingPar prepared.preludeFor
            Address.admissionHash prepared.binding limits prepared.records prepared.blobs
            prepared.hints.lookup with
        | .error e => .error (.admission e)
        | .ok (logical,tier) =>
          have checked : Ix.Kernel.Admission.checkUniformTieredUsing prepared.preludeFor
              Address.admissionHash prepared.binding limits prepared.records prepared.blobs
              prepared.hints.lookup = .ok (logical, tier) := by
            rw [← checkUniformTieredUsingPar_eq]; exact checkedPar
          .ok ⟨prepared,logical,tier,fromArtifact,checked⟩

/-- A receipt of preparation and of the tiered check that admits user axioms on
the logical part (`Admission.checkUniformTieredUsingUnder .allowUser`), with the
kernel's list of the user axioms among the logical declarations (`axioms`). Its
accept holds only under them, unless the list is empty, when it is a receipt of
the certified tiered entry (`TierReceiptConditional.toTierReceipt`). -/
structure TierReceiptConditional (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) where
  prepared : Prepared
  logical : Ix.Kernel.Env .anon
  tier : List (Ix.Kernel.Tier.TierConst .anon)
  axioms : List (Ix.Kernel.ConstantVal .anon)
  preparedFrom : prepareTiered artifact limits = .ok prepared
  checked : Ix.Kernel.Admission.checkUniformTieredUsingUnder .allowUser prepared.preludeFor
    Address.admissionHash prepared.binding limits prepared.records prepared.blobs
    prepared.hints.lookup = .ok ((logical, tier), axioms)

def checkTieredConditional (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except TierError (TierReceiptConditional artifact limits) :=
  match hpar : prepareRecordsPar artifact limits with
  | .error e => .error (.preparation e)
  | .ok input =>
    match prepareTieredFromInput artifact limits none input
        (by change prepareRecords artifact limits = .ok input; rw [← prepareRecordsPar_eq]; exact hpar) with
    | .error e => .error e
    | .ok ⟨prepared, fromArtifact⟩ =>
      match prepared.admitPins pins with
      | .error e => .error (.preparation e)
      | .ok () =>
        match checkedPar : checkUniformTieredUsingUnderPar .allowUser prepared.preludeFor
            Address.admissionHash prepared.binding limits prepared.records prepared.blobs
            prepared.hints.lookup with
        | .error e => .error (.admission e)
        | .ok ((logical, tier), axioms) =>
          have checked : Ix.Kernel.Admission.checkUniformTieredUsingUnder .allowUser
              prepared.preludeFor Address.admissionHash prepared.binding limits prepared.records
              prepared.blobs prepared.hints.lookup = .ok ((logical, tier), axioms) := by
            rw [← checkUniformTieredUsingUnderPar_eq]; exact checkedPar
          .ok ⟨prepared, logical, tier, axioms, fromArtifact, checked⟩

/-- **A tiered conditional receipt that lists no user axiom is a receipt of the
certified tiered entry**, with the same preparation, logical environment and
tier (T1, `Admission.checkUniformTieredUsingUnder_strict_of_nil`). -/
def TierReceiptConditional.toTierReceipt {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (receipt : TierReceiptConditional artifact limits) (noAxioms : receipt.axioms = []) :
    TierReceipt artifact limits where
  prepared := receipt.prepared
  logical := receipt.logical
  tier := receipt.tier
  preparedFrom := receipt.preparedFrom
  checked := Ix.Kernel.Admission.checkUniformTieredUsingUnder_strict_of_nil (policy := .allowUser) (by
    rw [← noAxioms]
    exact receipt.checked)

end Ix.RoleBinding.Artifact

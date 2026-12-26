import Ix.IxVM_A.V05.Hash
import Ix.IxVM_A.V05.Codec
import Ix.IxVM_A.V05.RoleTable
import Ix.IxVM_A.V05.RoleData
import Ix.IxVM.Refinement.Claim
import Ix.Cert.Stream
import IxCK.Kernel.Units
import IxCK.Kernel.Admission.Bytes.Theorems

/-! # Legacy v0.5 32-byte BLAKE3 byte admission, `prepareWith`/`prepareBare`, and `ReaderAdmissionWitness`

Explicit legacy v0.5 (`IxVM_A`) byte decoding, record preparation, and coherent reader admission
over 32-byte BLAKE3 (`IxVM.V05.blake3`), 32-byte Ixon record codecs (`IxVM.V05.Ixon`), and 32-byte
role-table admission (`IxVM.V05.admitBinding`, `IxVM.V05.preludeFor`), kept strictly separate from
the active v0.6 64-byte `B2M16` `Ix.Kernel.Admission` / `Ix.IxVM.Consistency.ReaderAdmission`.
-/

namespace IxVM.V05

open Ix.Kernel (RoleTable ConstRef)
open Ix.Kernel.Admission (Binding Limits Records Error ByteError ByteError.asLimit
  preflight uniqueKeys authenticate scanDepths expandedDepths streamContext readStream readStreamBare)
open Ix.Kernel.Reader (Prelude)
open IxVM.Refinement (View Draws BindingSeeds BindingSpecs TheoremsInProp UserAxiomsWithin
  LiteralSupportBound thmToOpaqueDefn)

/-! ## Legacy v0.5 canonical and bounded record decoding -/

/-- Canonical per-record reading contract for legacy v0.5 32-byte records. -/
structure CanonicalReads (maxBytes maxUnivNodes : Nat) (bytes : ByteArray)
    (constant : Ixon.Constant) : Prop where
  wire : IxVM.V05.Ixon.Constant.wireWF constant
  encoded : Ixon.serConstant constant = bytes
  bytesFit : bytes.size ≤ maxBytes
  nodesFit : _root_.Ixon.Bounded.univNodes constant.univs ≤ maxUnivNodes
  binders : constant.bindersCanonical = true
  modes : constant.modesCanonical = true

theorem canonical_deConstant_reads_iff (maxBytes maxUnivNodes : Nat) (bytes : ByteArray)
    (constant : Ixon.Constant) :
    IxVM.V05.Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = .ok constant ↔
      CanonicalReads maxBytes maxUnivNodes bytes constant := by
  rw [IxVM.V05.Ixon.Canonical.deConstant_ok_iff]
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

def decodeLoop (limits : Limits) : Nat → Records → Ix.Kernel.Ingress.Constants →
    Except ByteError Ix.Kernel.Ingress.Constants
  | _, [], reversed => .ok reversed.reverse
  | position, (address, bytes) :: rest, reversed => do
    let constant ← (IxVM.V05.Ixon.Canonical.deConstant limits.maxRecordBytes
      limits.maxRecordUnivNodes bytes).mapError (.decode position address)
    decodeLoop limits (position + 1) rest ((address, constant) :: reversed)

def decodeRecords (limits : Limits) (records : Records) :
    Except ByteError Ix.Kernel.Ingress.Constants :=
  decodeLoop limits 0 records []

def decodeWithin (limits : Limits) (records : Records) :
    Except ByteError Ix.Kernel.Ingress.Constants := do
  scanDepths limits records
  let constants ← (decodeRecords limits records).mapError ByteError.asLimit
  expandedDepths limits constants
  pure constants

inductive RecordsRead (limits : Limits) : Records → Ix.Kernel.Ingress.Constants → Prop where
  | nil : RecordsRead limits [] []
  | cons {address : Address} {bytes : ByteArray} {constant : Ixon.Constant}
      {rest : Records} {constants : Ix.Kernel.Ingress.Constants}
      (reads : CanonicalReads limits.maxRecordBytes limits.maxRecordUnivNodes bytes constant)
      (tail : RecordsRead limits rest constants) :
      RecordsRead limits ((address, bytes) :: rest) ((address, constant) :: constants)

theorem decodeLoop_spec {limits : Limits} {position : Nat} {records : Records}
    {reversed output : Ix.Kernel.Ingress.Constants}
    (accepted : decodeLoop limits position records reversed = .ok output) :
    ∃ constants, RecordsRead limits records constants ∧ output = reversed.reverse ++ constants := by
  induction records generalizing position reversed output with
  | nil =>
    simp only [decodeLoop, Except.ok.injEq] at accepted
    exact ⟨[], .nil, by simpa using accepted.symm⟩
  | cons pair rest ih =>
    rcases pair with ⟨address, bytes⟩
    cases decoded : IxVM.V05.Ixon.Canonical.deConstant limits.maxRecordBytes
        limits.maxRecordUnivNodes bytes with
    | error reason => simp [decodeLoop, decoded, Except.mapError, bind, Except.bind] at accepted
    | ok constant =>
      have tail : decodeLoop limits (position + 1) rest ((address, constant) :: reversed) =
          .ok output := by
        simpa [decodeLoop, decoded, Except.mapError, bind, Except.bind] using accepted
      obtain ⟨constants, reading, same⟩ := ih tail
      exact ⟨(address, constant) :: constants,
        .cons ((canonical_deConstant_reads_iff _ _ _ _).mp decoded) reading,
        by simpa [List.reverse_cons, List.append_assoc] using same⟩

theorem decodeLoop_complete {limits : Limits} {records : Records}
    {constants : Ix.Kernel.Ingress.Constants}
    (reading : RecordsRead limits records constants) (position : Nat)
    (reversed : Ix.Kernel.Ingress.Constants) :
    decodeLoop limits position records reversed = .ok (reversed.reverse ++ constants) := by
  induction reading generalizing position reversed with
  | nil => simp [decodeLoop]
  | cons reads _ ih =>
    have decoded := (canonical_deConstant_reads_iff _ _ _ _).mpr reads
    simp only [decodeLoop, decoded, Except.mapError, bind, Except.bind]
    simpa [List.reverse_cons, List.append_assoc] using ih (position + 1) (_ :: reversed)

theorem decodeRecords_ok_iff (limits : Limits) (records : Records)
    (constants : Ix.Kernel.Ingress.Constants) :
    decodeRecords limits records = .ok constants ↔ RecordsRead limits records constants := by
  constructor
  · intro accepted
    obtain ⟨decoded, reading, same⟩ := decodeLoop_spec accepted
    simpa only [List.reverse_nil, List.nil_append] using same ▸ reading
  · intro reading
    simpa [decodeRecords] using decodeLoop_complete reading 0 []

theorem decodeWithin_decodeRecords {limits : Limits} {records : Records}
    {constants : Ix.Kernel.Ingress.Constants} (h : decodeWithin limits records = .ok constants) :
    decodeRecords limits records = .ok constants := by
  unfold decodeWithin at h
  cases hs : scanDepths limits records with
  | error e => simp [hs, bind, Except.bind] at h
  | ok u =>
    cases hd : decodeRecords limits records with
    | error e => simp [hs, hd, bind, Except.bind, Except.mapError] at h
    | ok cs =>
      cases he : expandedDepths limits cs with
      | error e => simp [hs, hd, he, bind, Except.bind, Except.mapError] at h
      | ok v =>
        simp only [hs, hd, he, bind, Except.bind, pure, Except.pure, Except.mapError] at h
        rw [h]

def decodeLoopBare (limits : Limits) : Nat → Records → Ix.Kernel.Ingress.Constants →
    Except ByteError Ix.Kernel.Ingress.Constants
  | _, [], reversed => .ok reversed.reverse
  | position, (address, bytes) :: rest, reversed => do
    let constant ← (IxVM.V05.Ixon.Bounded.deConstant limits.maxRecordBytes
      limits.maxRecordUnivNodes bytes).mapError (.decode position address)
    decodeLoopBare limits (position + 1) rest ((address, constant) :: reversed)

def decodeRecordsBare (limits : Limits) (records : Records) :
    Except ByteError Ix.Kernel.Ingress.Constants :=
  decodeLoopBare limits 0 records []

def prepareWith (binding : Binding) (pre : Prelude .anon)
    (limits : Limits) (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except Error (Ix.Kernel.Evidences .anon × Array (Ix.Kernel.Declaration .anon)) := do
  (preflight limits records blobs).mapError Error.ofBytes
  (uniqueKeys records blobs).mapError Error.ofBytes
  (authenticate blake3 records blobs).mapError Error.ofBytes
  let t ← (admitBinding binding).mapError .binding
  let constants ← (decodeWithin limits records).mapError Error.ofBytes
  let (ev, decls) ← readStream blake3 t pre constants blobs hint
  pure (ev, Ix.Kernel.Frontend.preparePrelude pre.ix decls)

def prepareBare (binding : Binding) (pre : Prelude .anon)
    (limits : Limits) (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except Error (Ix.Kernel.Evidences .anon × Array (Ix.Kernel.Declaration .anon)) := do
  (preflight limits records blobs).mapError Error.ofBytes
  (uniqueKeys records blobs).mapError Error.ofBytes
  (authenticate blake3 records blobs).mapError Error.ofBytes
  let t ← (admitBinding binding).mapError .binding
  let constants ← (decodeRecordsBare limits records).mapError Error.ofBytes
  let (ev, decls) ← readStreamBare blake3 t pre constants blobs hint
  pure (ev, Ix.Kernel.Frontend.preparePrelude pre.ix decls)

/-! ## Legacy v0.5 authentic view and coherent reader admission -/

/-- Legacy v0.5 authentic view: stored under 32-byte BLAKE3 hashes with canonical 32-byte Ixon
records. -/
def View.Authentic (V : View) : Prop :=
  (∀ a lc, V.env.consts.get? a = some lc →
    blake3 lc.rawBytes = a ∧
      ∃ c, lc.get? = some c ∧ IxVM.V05.Ixon.Constant.wireWF c ∧ Ixon.serConstant c = lc.rawBytes) ∧
  (∀ a bytes, V.env.blobs.get? a = some bytes → blake3 bytes = a) ∧
  (∀ rb, V.env.roleBinding = some rb → blake3 rb.bytes = rb.address)

/-- Every decoded-cache answer is the answer of legacy v0.5 32-byte exact decoding. -/
def ReaderCacheCoherent (E : Ixon.Env) : Prop :=
  ∀ a lc, E.consts.get? a = some lc →
    lc.get? = (IxVM.V05.Ixon.deConstantExact lc.rawBytes).toOption

/-- Legacy v0.5 abstract acceptance in a view (used by `TableAdmitted`). -/
def AcceptsIn (V : View) (σ : IxVM.Refinement.Scope) (S : Address → Prop)
    (Q : Binding → Ix.Kernel.Env .anon → List (Ix.Kernel.Declaration .anon) → Prop :=
      fun _ _ _ => True) : Prop :=
  ∃ (E : Ixon.Env) (limits : Limits) (order : List Address) (envA : Ix.Kernel.Env .anon),
    Draws E V.env ∧ (∀ a, S a → E.consts.contains a = true) ∧
    ∃ (t : RoleTable) (pre : Prelude .anon) (ev : Ix.Kernel.Evidences .anon)
      (ds : Array (Ix.Kernel.Declaration .anon)),
      admitBinding σ.binding = .ok t ∧
      Ix.Cert.ClosureOrderAt t E S order ∧
      Ix.Kernel.Admission.admitAxiomPolicy σ.policy t = .ok () ∧
      preludeFor t = .ok pre ∧
      prepareWith σ.binding pre limits (Ix.Cert.recordsOf E order) (Ix.Cert.blobsOf E order)
        (Ix.Cert.hintsOf E) = .ok (ev, ds) ∧
      Ix.Kernel.Cached.AcceptsRefUnder σ.policy .verified ev (ds.toList.map thmToOpaqueDefn) envA ∧
      TheoremsInProp envA ds.toList ∧ UserAxiomsWithin σ.axioms ds.toList ∧
      Q σ.binding envA ds.toList

/-- Legacy v0.5 abstract table admission. -/
def TableAdmitted (V : View) (b : Binding) : Prop :=
  ∃ t : RoleTable, admitBinding b = .ok t ∧ LiteralSupportBound t ∧
    AcceptsIn V (IxVM.Refinement.Scope.strict b) (BindingSeeds t) (BindingSpecs t)

theorem AcceptsIn.acceptsRefUnder {V : View} {σ : IxVM.Refinement.Scope} {S : Address → Prop}
    {Q : Binding → Ix.Kernel.Env .anon → List (Ix.Kernel.Declaration .anon) → Prop}
    (h : AcceptsIn V σ S Q) :
    ∃ ev ds envA,
      Ix.Kernel.Cached.AcceptsRefUnder σ.policy .verified ev (ds.map thmToOpaqueDefn) envA ∧
      TheoremsInProp envA ds ∧ UserAxiomsWithin σ.axioms ds ∧ Q σ.binding envA ds := by
  obtain ⟨_, _, _, envA, -, -, _, _, ev, ds, -, -, -, -, -, accepted, thms, within, q⟩ := h
  exact ⟨ev, ds.toList, envA, accepted, thms, within, q⟩

theorem AcceptsIn.acceptsRef {V : View} {b : Binding} {S : Address → Prop}
    {Q : Binding → Ix.Kernel.Env .anon → List (Ix.Kernel.Declaration .anon) → Prop}
    (h : AcceptsIn V (IxVM.Refinement.Scope.strict b) S Q) :
    ∃ ev ds envA,
      Ix.Kernel.Cached.AcceptsRef .verified ev (ds.map thmToOpaqueDefn) envA ∧
      TheoremsInProp envA ds ∧ Q b envA ds := by
  obtain ⟨ev, ds, envA, accepted, thms, -, q⟩ := h.acceptsRefUnder
  exact ⟨ev, ds, envA, Ix.Kernel.Cached.acceptsRefUnder_strict.mp accepted, thms, q⟩

/-- Legacy v0.5 canonical-storage invariant (32-byte `IxVM.V05.Ixon.Constant.wireWF`). -/
def StoredCanonical (ixe : Ixon.Env) (order : List Address) : Prop :=
  ∀ a ∈ order, ∀ lc, ixe.consts.get? a = some lc →
    ∃ c, lc.get? = some c ∧ IxVM.V05.Ixon.Constant.wireWF c ∧
      Ixon.serConstant c = lc.rawBytes ∧ c.bindersCanonical = true ∧
      c.bindersComplete = true ∧ c.modesCanonical = true

/-- Concrete accepted v0.5 reader run over one coherent 32-byte store. -/
structure ReaderAdmissionData (V : View) (b : Binding) where
  table : RoleTable
  env : Ixon.Env
  limits : Limits
  order : List Address
  prelude : Prelude .anon
  state : Ix.Kernel.Reader.State .anon
  fullDecls : Array (Ix.Kernel.Reader.CDecl .anon)
  checkedEnv : Ix.Kernel.Env .anon
  admitted : admitBinding b = .ok table
  literalSupport : LiteralSupportBound table
  draws : Draws env V.env
  coherent : ReaderCacheCoherent env
  seedsStored : ∀ a, BindingSeeds table a → env.consts.contains a = true
  closure : Ix.Cert.ClosureOrderAt table env (BindingSeeds table) order
  preludeRead : preludeFor table = .ok prelude
  read : Ix.Kernel.Reader.readRecords
    (streamContext blake3 table prelude
      (Ix.Cert.Stream.decodedOf env order) (Ix.Cert.blobsOf env order) (Ix.Cert.hintsOf env))
    prelude.state (Ix.Cert.Stream.decodedOf env order).toArray = .ok (state, fullDecls)
  prepared : prepareWith b prelude limits
    (Ix.Cert.recordsOf env order) (Ix.Cert.blobsOf env order) (Ix.Cert.hintsOf env) =
    .ok (Ix.Kernel.Reader.evidenceOf
      (streamContext blake3 table prelude
        (Ix.Cert.Stream.decodedOf env order) (Ix.Cert.blobsOf env order) (Ix.Cert.hintsOf env))
      state table, Ix.Kernel.Frontend.preparePrelude prelude.ix fullDecls)
  accepted : Ix.Kernel.Cached.AcceptsRef .verified
    (Ix.Kernel.Reader.evidenceOf
      (streamContext blake3 table prelude
        (Ix.Cert.Stream.decodedOf env order) (Ix.Cert.blobsOf env order) (Ix.Cert.hintsOf env))
      state table)
    ((Ix.Kernel.Frontend.preparePrelude prelude.ix fullDecls).toList.map thmToOpaqueDefn)
    checkedEnv
  theorems : TheoremsInProp checkedEnv
    (Ix.Kernel.Frontend.preparePrelude prelude.ix fullDecls).toList
  specifications : BindingSpecs table b checkedEnv
    (Ix.Kernel.Frontend.preparePrelude prelude.ix fullDecls).toList
  userAxioms : UserAxiomsWithin (fun _ => False)
    (Ix.Kernel.Frontend.preparePrelude prelude.ix fullDecls).toList
  units : Ix.Kernel.checkUnits (Ix.Kernel.Frontend.preparePrelude prelude.ix fullDecls) = .ok ()
  noProjRewrites : state.projRewrites = 0
  fallbackRecordsAgree :
    ∀ a ∈ order, ∀ lc, env.consts.get? a = some lc →
      ∀ c, (a, c) ∈ prelude.records ++ prelude.evidence → lc.rawBytes = Ixon.serConstant c
  fallbackRecordBlobsAgree :
    ∀ a bytes, (a, bytes) ∈ Ix.Cert.blobsOf env order →
      ∀ c, (a, c) ∈ prelude.records ++ prelude.evidence → bytes = Ixon.serConstant c
  selectedRecordBlobsAgree :
    ∀ a ∈ order, ∀ lc, env.consts.get? a = some lc →
      ∀ bytes, (a, bytes) ∈ Ix.Cert.blobsOf env order → bytes = lc.rawBytes

/-- Every selected record is physically held by `V`. -/
structure ReaderAdmissionWitness (V : View) (b : Binding)
    extends ReaderAdmissionData V b where
  selectedRecordsInView :
    ∀ a ∈ order, ∀ lc, env.consts.get? a = some lc →
      ∃ lcV, V.env.consts.get? a = some lcV ∧ lcV.rawBytes = lc.rawBytes

theorem ReaderAdmissionData.tableAdmitted {V : View} {b : Binding}
    (w : ReaderAdmissionData V b) : TableAdmitted V b := by
  refine ⟨w.table, w.admitted, w.literalSupport,
    w.env, w.limits, w.order, w.checkedEnv, w.draws, w.seedsStored,
    w.table, w.prelude, _, _, w.admitted, w.closure, rfl,
    w.preludeRead, w.prepared, ?_, w.theorems, w.userAxioms, w.specifications⟩
  exact Ix.Kernel.Cached.acceptsRefUnder_strict.mpr w.accepted

theorem ReaderAdmissionWitness.tableAdmitted {V : View} {b : Binding}
    (w : ReaderAdmissionWitness V b) : TableAdmitted V b :=
  w.toReaderAdmissionData.tableAdmitted

end IxVM.V05

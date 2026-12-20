import Ix.HostAdmission.Fidelity
import IxCK.Kernel.Admission.TheoremConsumer

/-! # A requested theorem in an authenticated host statement -/

namespace Ix.HostAdmission

open Ix.Kernel Ix.Kernel.Admission Ix.Kernel.Reader Ix.RoleBinding

variable {artifact : Ixon.Env} {limits : Limits} {statement : Statement}
  {subject owner : Address} {target c : Ixon.Constant} {i : Nat} {d : Ixon.Definition}

/-- Select by decoding committed bytes. The optional materialized constant
in a lazy record is outside the commitment. -/
def DecodedAt (artifact : Ixon.Env) (limits : Limits) (a : Address) (c : Ixon.Constant) : Prop :=
  ∃ lc, artifact.consts[a]? = some lc ∧
    Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes lc.rawBytes = .ok c

/-- A projection requires two openings. Its index refers to a definition
in its owner's original member array. -/
inductive TheoremSlot (artifact : Ixon.Env) (limits : Limits) :
    Address → Ixon.Constant → Address → Ixon.Constant → Nat → Ixon.Definition → Prop where
  | single {a c d} (found : DecodedAt artifact limits a c) (info : c.info = .defn d)
      (kind : d.kind = .thm) : TheoremSlot artifact limits a c a c 0 d
  | projected {a target c p ms d}
      (found : DecodedAt artifact limits a target) (proj : target.info = .dPrj p)
      (block : DecodedAt artifact limits p.block c)
      (info : c.info = .muts ms) (slot : ms[p.idx.toNat]? = some (.defn d))
      (kind : d.kind = .thm) :
      TheoremSlot artifact limits a target p.block c p.idx.toNat d

private theorem DecodedAt.opens {p : Artifact.Prepared}
    (found : DecodedAt artifact limits subject target)
    (coverage : Artifact.WholeCoverage artifact limits p) :
    OpensRecord p.records limits subject target := by
  obtain ⟨lc, selected, decoded⟩ := found
  exact ⟨lc.rawBytes, coverage.at_key selected, decoded⟩

private theorem TheoremSlot.opening {p : Artifact.Prepared}
    (slot : TheoremSlot artifact limits subject target owner c i d)
    (coverage : Artifact.WholeCoverage artifact limits p) :
    TheoremOpening p.records limits subject target owner c i d := by
  cases slot with
  | single found info kind => exact .single (found.opens coverage) info kind
  | projected found proj block info atIndex kind =>
    exact .projected (found.opens coverage) proj (block.opens coverage) info atIndex kind

private theorem Run.partition {run : Run artifact limits} {cs : Ingress.Constants}
    (tier : run.tierReading cs) :
    let p := run.prepared
    run.logicalRecords cs = cs ∨ run.logicalRecords cs = (partitionTier cs).1 ∧
      ∃ tds, readTier (streamContext Address.admissionHash p.table p.pre cs p.blobs p.hints.lookup)
        (partitionTier cs).2 = .ok tds := by
  cases run with
  | logical => exact .inl rfl
  | tiered receipt =>
    obtain ⟨tds, read, _⟩ := tier
    exact .inr ⟨rfl, tds, read⟩

/-- The requested hash opens a logical theorem. Its declaration is checked
at the prefix in which it occurs. Its type and effective proof are annotated
and checked in that same environment. The declaration in the final environment
retains the effective proof before annotation. -/
theorem Checked.theoremAt (V : Type u) [SetTheory V]
    (checked : Checked statement artifact limits)
    (slot : TheoremSlot artifact limits subject target owner c i d) :
    let run := checked.run
    let p := run.prepared
    Address.admissionHash p.binding.bytes = statement.bindingHash ∧
    Merkle.root (p.records.map Prod.fst).toArray = .ok (some statement.contentRoot) ∧
    subject = Address.admissionHash (Ixon.serConstant target) ∧
    owner = Address.admissionHash (Ixon.serConstant c) ∧
    ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
      (subject, target) ∈ cs ∧ (owner, c) ∈ run.logicalRecords cs ∧
      LogicalFidelity V Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup limits.fold run.logicalEnv ev ds ∧
      let cx := streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup
      resolveSource cx.store subject target = some (.member owner i) ∧
      ∃ left right st prior stored name declared raw before after F ty proof,
        let lps := singletonLps d.lvls
        let cv : CVal .anon := ⟨name, lps, declared⟩
        let effective := (projRewrite st cv raw).getD raw
        let decl := Declaration.thmDecl cv effective
        run.logicalRecords cs = left ++ (owner, c) :: right ∧
        StoredStreamRead (readRecordBare cx) p.pre.state left st prior stored ∧
        cx.memberKey (.member owner i) = .ok name ∧
        (definitionMemberReader cx owner c).read d.typ = .ok declared ∧
        (definitionMemberReader cx owner c).read d.value = .ok raw ∧
        (decl, none) ∈ ds.toList ∧
        checkDeclU .verified (fueledOps .verified F) ev before decl none = .ok after ∧
        Cached.PushChain Env.empty (mkFEnv before) ∧ Cached.PushChain after (mkFEnv run.logicalEnv) ∧
        Semantics.ConstantValRun .verified F before cv ty ∧
        Semantics.ValueFrontRun .verified F before cv effective ty proof ∧
        AnnotOf declared ty ∧ AnnotOf effective proof ∧
        BinderFidelity before F 0 ty ∧ BinderFidelity before F 0 proof ∧
        (∃ sort u, inferTypeCore .verified before F 0 ty = .ok sort ∧
          ensureSortCore .verified before F 0 sort = .ok u ∧ Level.isEquiv u .zero = some true) ∧
        run.logicalEnv.find? name = some (.thmInfo ⟨name, lps, ty⟩ effective) ∧
        TheoremAt V run.logicalEnv name lps declared effective := by
  obtain ⟨coverage, auth, binding, root, rows, ev, ds, decoded, fidelity, _, tier⟩ := checked.fidelity V
  obtain ⟨hs, ho, here, logical, reading⟩ :=
    fidelity.theoremAt auth decoded (Run.partition tier) (slot.opening coverage)
  exact ⟨binding, root, hs, ho, rows, ev, ds, decoded, here, logical, fidelity, reading⟩

open private Ix.Kernel.Admission.omittedReading from IxCK.Kernel.Admission.TheoremConsumer

/-- A projection absent from the artifact is identified by writing it
from the physical slot of the decoded owner. The checked host roots cover
the owner. The projected address is reconstructed, not an input row. -/
theorem Checked.omittedTheoremAt (V : Type u) [SetTheory V]
    (checked : Checked statement artifact limits)
    (absent : artifact.consts[subject]? = none)
    (block : DecodedAt artifact limits owner c)
    {ms : Array Ixon.MutConst} (info : c.info = .muts ms)
    (member : ms[i]? = some (.defn d)) (kind : d.kind = .thm)
    (written : Egress.writeProjection .definition (.member owner i) = .ok target)
    (address : subject = Address.admissionHash (Ixon.serConstant target)) :
    let run := checked.run
    let p := run.prepared
    Address.admissionHash p.binding.bytes = statement.bindingHash ∧
    Merkle.root (p.records.map Prod.fst).toArray = .ok (some statement.contentRoot) ∧
    owner = Address.admissionHash (Ixon.serConstant c) ∧
    ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
      subject ∉ cs.map Prod.fst ∧ (owner, c) ∈ run.logicalRecords cs ∧
      LogicalFidelity V Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup limits.fold run.logicalEnv ev ds ∧
      let cx := streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup
      cx.reconstruct (.member owner i) = some subject ∧
      TheoremReading V cx p.pre.state (run.logicalRecords cs) run.logicalEnv ev ds
        subject target owner c i d := by
  obtain ⟨coverage, auth, binding, root, cs, ev, ds, decoded, fidelity, _, tier⟩ := checked.fidelity V
  have missing : subject ∉ checked.run.prepared.records.map Prod.fst := by
    intro mem
    obtain ⟨⟨_, bytes⟩, found, rfl⟩ := List.mem_map.mp mem
    have bad := coverage.mem_iff.mp found
    rw [absent] at bad
    cases bad
  obtain ⟨hash, notHere, logical, reading⟩ :=
    Ix.Kernel.Admission.omittedReading fidelity auth decoded (Run.partition tier)
      ⟨missing, block.opens coverage, ⟨ms, info, member⟩, kind, written, address⟩
  exact ⟨binding, root, hash, cs, ev, ds, decoded, notHere, logical, fidelity, reading⟩

end Ix.HostAdmission

#guard_kernel_axioms Ix.HostAdmission.Checked.theoremAt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.HostAdmission.Checked.omittedTheoremAt [propext, Classical.choice, Quot.sound]

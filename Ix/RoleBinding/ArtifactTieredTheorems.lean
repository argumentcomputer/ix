import Ix.RoleBinding.ArtifactTiered
import Ix.RoleBinding.ArtifactOrderTheorems
import Ix.RoleBinding.ArtifactTheorems
import IxCK.Kernel.Admission.TierTheorems
import IxCK.Kernel.Admission.Reference

namespace Ix.RoleBinding.Artifact

theorem TierReceipt.strongModel (V : Type u) [Ix.Kernel.SetTheory V]
    {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits} (receipt : TierReceipt artifact limits) :
    Nonempty (Ix.Kernel.Cached.StrongModel V receipt.logical) := by
  obtain ⟨_, _, _, _, _, _, _, checked⟩ := Ix.Kernel.Admission.checkBytesTieredUsing_ok receipt.checked
  obtain ⟨_, _, folded⟩ := Ix.Kernel.Admission.checkConstantsWith_checkDecls
    (Ix.Kernel.Admission.checkConstantsTiered_ok V checked).1
  exact Ix.Kernel.Cached.checkDecls_strongModel_cfg V folded

theorem TierReceipt.authentic {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (receipt : TierReceipt artifact limits) :
    Ix.Kernel.Admission.Authentic Address.admissionHash receipt.prepared.records receipt.prepared.blobs ∧
      Address.admissionHash receipt.prepared.binding.bytes = receipt.prepared.binding.address := by
  obtain ⟨authentic, _, _, _, admitted, _, _, _⟩ :=
    Ix.Kernel.Admission.checkBytesTieredUsing_ok receipt.checked
  exact ⟨authentic, ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ _).mp admitted).authentic⟩

/-- **Tier typing with `readTier` fidelity (`IX-49`)**: the logical environment
is well formed and misses every tier constant, extending it with opaque tier
constants stays well formed, and the tier constants are typed in their scope
over the exact declarations produced by `readTier` on the tier partition of the
decoded artifact records. -/
theorem TierReceipt.typed (V : Type u) [Ix.Kernel.SetTheory V]
    {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits} (receipt : TierReceipt artifact limits) :
    Ix.Kernel.EnvWF receipt.logical ∧ (∀ c ∈ receipt.tier, receipt.logical.find? c.cv.name = none) ∧
      Ix.Kernel.EnvWF (receipt.logical.extendOpaque receipt.tier) ∧
      ∃ t pre constants tds,
        Ix.Kernel.Admission.admitBinding Address.admissionHash receipt.prepared.binding = .ok t ∧
        receipt.prepared.preludeFor t = .ok pre ∧
        Ix.Kernel.Admission.decodeRecords limits receipt.prepared.records = .ok constants ∧
        Ix.Kernel.Admission.readTier
          (Ix.Kernel.Admission.streamContext Address.admissionHash t pre constants
            receipt.prepared.blobs receipt.prepared.hints.lookup)
          (Ix.Kernel.Admission.partitionTier constants).2 = .ok tds ∧
        ∀ c ∈ receipt.tier, Ix.Kernel.Tier.TypedIn receipt.logical (tds.toList.map (·.2)) receipt.tier c := by
  obtain ⟨_, t, pre, constants, ht, hpre, hdec, checked⟩ :=
    Ix.Kernel.Admission.checkBytesTieredUsing_ok receipt.checked
  obtain ⟨_, wf, fresh, wfT, tds, hread, typed⟩ := Ix.Kernel.Admission.checkConstantsTiered_ok V checked
  exact ⟨wf, fresh, wfT, t, pre, constants, tds, ht, hpre, hdec, hread, typed⟩

/-- **Tier typing with `readTier` fidelity for an explicit-order tier receipt (`IX-49`)**. -/
theorem OrderedTierReceipt.typed (V : Type u) [Ix.Kernel.SetTheory V]
    {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits} {order : Array Address}
    (receipt : OrderedTierReceipt artifact limits order) :
    Ix.Kernel.EnvWF receipt.logical ∧ (∀ c ∈ receipt.tier, receipt.logical.find? c.cv.name = none) ∧
      Ix.Kernel.EnvWF (receipt.logical.extendOpaque receipt.tier) ∧
      ∃ t pre constants tds,
        Ix.Kernel.Admission.admitBinding Address.admissionHash receipt.prepared.binding = .ok t ∧
        receipt.prepared.preludeFor t = .ok pre ∧
        Ix.Kernel.Admission.decodeRecords limits receipt.prepared.records = .ok constants ∧
        Ix.Kernel.Admission.readTier
          (Ix.Kernel.Admission.streamContext Address.admissionHash t pre constants
            receipt.prepared.blobs receipt.prepared.hints.lookup)
          (Ix.Kernel.Admission.partitionTier constants).2 = .ok tds ∧
        ∀ c ∈ receipt.tier, Ix.Kernel.Tier.TypedIn receipt.logical (tds.toList.map (·.2)) receipt.tier c := by
  obtain ⟨_, t, pre, constants, ht, hpre, hdec, checked⟩ :=
    Ix.Kernel.Admission.checkBytesTieredUsing_ok receipt.checked
  obtain ⟨_, wf, fresh, wfT, tds, hread, typed⟩ := Ix.Kernel.Admission.checkConstantsTiered_ok V checked
  exact ⟨wf, fresh, wfT, t, pre, constants, tds, ht, hpre, hdec, hread, typed⟩

/-- A tiered conditional receipt that lists no user axiom has the certified
tiered receipt's model of its logical part: it is that receipt
(`TierReceiptConditional.toTierReceipt`, T1). -/
theorem TierReceiptConditional.strongModel_of_nil (V : Type u) [Ix.Kernel.SetTheory V]
    {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (receipt : TierReceiptConditional artifact limits) (noAxioms : receipt.axioms = []) :
    Nonempty (Ix.Kernel.Cached.StrongModel V receipt.logical) :=
  (receipt.toTierReceipt noAxioms).strongModel V

private theorem prepareTieredFor_preludePinned {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} {requested : Option (Array Address)}
    {p : Prepared} (h : prepareTieredFor artifact limits requested = .ok p) :
    ∃ committedTable,
      Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
      (∀ r ∈ Ix.Kernel.preludeShape.flatten,
        p.table.addressOf? r = committedTable.addressOf? r) ∧
      p.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable := by
  unfold prepareTieredFor at h
  cases hp : prepareRecordsFor artifact limits requested with
  | error e => simp [hp, Except.mapError, bind, Except.bind] at h
  | ok input =>
    simp only [hp, Except.mapError, bind, Except.bind] at h
    generalize hpart : Ix.Kernel.Admission.partitionTier input.constants = parts at h
    obtain ⟨logical, tier⟩ := parts
    dsimp only at h
    by_cases hlen : (logical.length + tier.size == input.constants.length) = true
    · simp only [hlen, ↓reduceIte] at h
      cases hfence : Ix.Kernel.Admission.fenceOf logical tier with
      | some pair => simp [hfence, throw, throwThe, MonadExceptOf.throw] at h
      | none =>
        simp only [hfence] at h
        cases hread : Ix.Kernel.Admission.readStream Address.admissionHash input.prepared.table
            input.prepared.pre logical input.prepared.blobs input.prepared.hints.lookup with
        | error e => simp [hread] at h
        | ok pair =>
          obtain ⟨ev, ds⟩ := pair
          simp only [hread] at h
          cases hev : checkEvidence input.prepared.table ev
              (Ix.Kernel.Frontend.preparePrelude input.prepared.pre.ix ds) with
          | error e => simp [hev] at h
          | ok u =>
            simp only [hev, pure, Except.pure, Except.ok.injEq] at h
            subst h
            obtain ⟨committedTable, _, hdef, _, hEqAddr, hpin, -⟩ :=
              prepareRecordsFor_preludePinned hp
            exact ⟨committedTable, hdef, hEqAddr, hpin⟩
    · simp [hlen, throw, throwThe, MonadExceptOf.throw] at h

/-- **Prelude-role pinning for any certified `TierReceipt` (`IX-12`)**: every prelude role
bound by the artifact's role table agrees with the committed default role table. -/
theorem TierReceipt.preludePinned {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (receipt : TierReceipt artifact limits) :
    ∃ committedTable,
      Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
      (∀ r ∈ Ix.Kernel.preludeShape.flatten,
        receipt.prepared.table.addressOf? r = committedTable.addressOf? r) ∧
      receipt.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable :=
  prepareTieredFor_preludePinned receipt.preparedFrom

/-- **Prelude-role pinning for any certified `OrderedTierReceipt` (`IX-12`)**. -/
theorem OrderedTierReceipt.preludePinned {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {order : Array Address} (receipt : OrderedTierReceipt artifact limits order) :
    ∃ committedTable,
      Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
      (∀ r ∈ Ix.Kernel.preludeShape.flatten,
        receipt.prepared.table.addressOf? r = committedTable.addressOf? r) ∧
      receipt.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable :=
  prepareTieredFor_preludePinned receipt.preparedFrom

/-- Every accepted `Artifact.checkTieredFromInput` run enforces `admitPinnedRoles pins`
on the artifact's role table. -/
theorem checkTieredFromInput_admitPins_ok {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {input : PreparedRecords} {hinput : prepareRecords artifact limits = .ok input}
    {pins : Ix.Kernel.Admission.RolePins} {receipt : TierReceipt artifact limits}
    (h : checkTieredFromInput artifact limits input hinput pins = .ok receipt) :
    Ix.Kernel.Admission.admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkTieredFromInput at h
  split at h
  · cases h
  · rename_i prepared fromArtifact _
    split at h
    · cases h
    · rename_i hpins
      split at h
      · cases h
      · have hEq : prepared = receipt.prepared :=
          Except.ok.inj (congrArg (Except.map TierReceipt.prepared) h)
        rw [← hEq]
        exact admitPins_ok hpins

/-- Every accepted `Artifact.checkTiered` run enforces `admitPinnedRoles pins`
on the artifact's role table. -/
theorem checkTiered_admitPins_ok {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {pins : Ix.Kernel.Admission.RolePins} {receipt : TierReceipt artifact limits}
    (h : checkTiered artifact limits pins = .ok receipt) :
    Ix.Kernel.Admission.admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkTiered at h
  split at h
  · cases h
  · exact checkTieredFromInput_admitPins_ok h

/-- Every accepted `Artifact.checkTieredAt` run enforces `admitPinnedRoles pins`
on the artifact's role table. -/
theorem checkTieredAt_admitPins_ok {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {order : Array Address} {pins : Ix.Kernel.Admission.RolePins}
    {receipt : OrderedTierReceipt artifact limits order}
    (h : checkTieredAt artifact limits order pins = .ok receipt) :
    Ix.Kernel.Admission.admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkTieredAt at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i prepared fromArtifact _
      split at h
      · cases h
      · rename_i hpins
        split at h
        · cases h
        · have hEq : prepared = receipt.prepared :=
            Except.ok.inj (congrArg (Except.map OrderedTierReceipt.prepared) h)
          rw [← hEq]
          exact admitPins_ok hpins

/-- **Default-table role-pinning soundness for `Artifact.checkTiered` under `.committed` (`IX-17` / `IX-56`)**:
an accepted tiered receipt binds every pinned role identically to `Reader.defaultTable` (or leaves it unbound). -/
theorem checkTiered_pinned_committed {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {receipt : TierReceipt artifact limits}
    (h : checkTiered artifact limits .committed = .ok receipt) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧ receipt.prepared.table.PinnedTo d :=
  Ix.Kernel.Admission.admitPinnedRoles_committed (checkTiered_admitPins_ok h)

/-- **Trust-anchor role-pinning soundness for `Artifact.checkTiered` under `.trustAnchors` (`IX-17` / `IX-56`)**. -/
theorem checkTiered_pinned_trustAnchors {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {receipt : TierReceipt artifact limits}
    (h : checkTiered artifact limits .trustAnchors = .ok receipt) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧
      receipt.prepared.table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d :=
  Ix.Kernel.Admission.admitPinnedRoles_trustAnchors (checkTiered_admitPins_ok h)

/-- **Default-table role-pinning soundness for `Artifact.checkTieredAt` under `.committed` (`IX-17` / `IX-56`)**. -/
theorem checkTieredAt_pinned_committed {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {order : Array Address} {receipt : OrderedTierReceipt artifact limits order}
    (h : checkTieredAt artifact limits order .committed = .ok receipt) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧ receipt.prepared.table.PinnedTo d :=
  Ix.Kernel.Admission.admitPinnedRoles_committed (checkTieredAt_admitPins_ok h)

/-- **Trust-anchor role-pinning soundness for `Artifact.checkTieredAt` under `.trustAnchors` (`IX-17` / `IX-56`)**. -/
theorem checkTieredAt_pinned_trustAnchors {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {order : Array Address} {receipt : OrderedTierReceipt artifact limits order}
    (h : checkTieredAt artifact limits order .trustAnchors = .ok receipt) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧
      receipt.prepared.table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d :=
  Ix.Kernel.Admission.admitPinnedRoles_trustAnchors (checkTieredAt_admitPins_ok h)

end Ix.RoleBinding.Artifact

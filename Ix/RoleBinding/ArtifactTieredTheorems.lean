import Ix.RoleBinding.ArtifactTiered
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

end Ix.RoleBinding.Artifact

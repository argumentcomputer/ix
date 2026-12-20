import Ix.HostAdmission.Fidelity
import Ix.HostAdmission.V2
import IxCK.Kernel.Audit.Axioms

/-! # The pin policy of an accepted host check or replay

V1 statements omit the policy. It comes from the actual admission call,
including on replay. A v2 replay additionally compares the local header
with the supplied bytes before reissuing the statement.
-/

namespace Ix.RoleBinding.Artifact

open Ix.Kernel.Admission
open private Ix.RoleBinding.Artifact.checkFromInput_admitPins_ok
  Ix.RoleBinding.Artifact.admitPins_ok from Ix.RoleBinding.ArtifactTheorems

variable {artifact : Ixon.Env} {limits : Limits} {pins : RolePins}

theorem checkFromInput_pins {input : PreparedRecords}
    {hinput : prepareRecords artifact limits = .ok input} {receipt : Receipt artifact limits}
    (h : checkFromInput artifact limits input hinput pins = .ok receipt) :
    admitPinnedRoles pins receipt.prepared.table = .ok () :=
  Ix.RoleBinding.Artifact.checkFromInput_admitPins_ok h

theorem checkTieredFromInput_pins {input : PreparedRecords}
    {hinput : prepareRecords artifact limits = .ok input} {receipt : TierReceipt artifact limits}
    (h : checkTieredFromInput artifact limits input hinput pins = .ok receipt) :
    admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkTieredFromInput at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i passed
  split at h
  · cases h
  cases h
  exact Ix.RoleBinding.Artifact.admitPins_ok passed

theorem checkTiered_pins {receipt : TierReceipt artifact limits}
    (h : checkTiered artifact limits pins = .ok receipt) :
    admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkTiered at h
  split at h
  · cases h
  exact checkTieredFromInput_pins h

theorem checkTieredAt_pins {order : Array Address} {receipt : OrderedTierReceipt artifact limits order}
    (h : checkTieredAt artifact limits order pins = .ok receipt) :
    admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkTieredAt at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i passed
  split at h
  · cases h
  cases h
  exact Ix.RoleBinding.Artifact.admitPins_ok passed

theorem checkConditional_pins {receipt : ReceiptConditional artifact limits}
    (h : checkConditional artifact limits pins = .ok receipt) :
    admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkConditional at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i passed
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact Ix.RoleBinding.Artifact.admitPins_ok passed

theorem checkTieredConditional_pins {receipt : TierReceiptConditional artifact limits}
    (h : checkTieredConditional artifact limits pins = .ok receipt) :
    admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkTieredConditional at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i passed
  split at h
  · cases h
  cases h
  exact Ix.RoleBinding.Artifact.admitPins_ok passed

end Ix.RoleBinding.Artifact

namespace Ix.HostAdmission

open Ix.Kernel Ix.Kernel.Admission Ix.RoleBinding

variable {artifact : Ixon.Env} {limits : Limits} {pins : RolePins} {statement : Statement}
  {checked : Checked statement artifact limits}

/-- Each role covered by this policy is either unbound or bound at the
address from the committed table. The library also offers an unpinned mode. -/
def Pinned (pins : RolePins) (table : RoleTable) : Prop :=
  match pins with
  | .committed => ∃ reference, Reader.defaultTable = .ok reference ∧ table.PinnedTo reference
  | .trustAnchors => ∃ reference, Reader.defaultTable = .ok reference ∧
      table.PinnedRoles Role.trustAnchorsPinned reference
  | .asBound => True

theorem pinned_of_admit {t : RoleTable} (ok : admitPinnedRoles pins t = .ok ()) :
    Pinned pins t := by
  cases pins with
  | committed => exact admitPinnedRoles_committed ok
  | trustAnchors => exact admitPinnedRoles_trustAnchors ok
  | asBound => trivial

private theorem passed_map {ε α β : Type} {x : Except ε α} {f : α → β}
    {g : ε → Error} {v : β}
    (h : (x.map f).mapError g = .ok v) : ∃ a, x = .ok a ∧ f a = v := by
  cases x with
  | error => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem certify_admitPins
    (h : certify artifact limits pins = .ok ⟨statement, checked⟩) :
    admitPinnedRoles pins checked.run.prepared.table = .ok () := by
  unfold certify at h
  dsimp only at h
  split at h
  case isFalse => cases h
  split at h
  · cases h
  split at h
  all_goals
    obtain ⟨run, hr, hs⟩ := bind_ok h
    split at hs
    · cases hs
    cases hs
  · obtain ⟨receipt, accepted, rfl⟩ := passed_map hr
    exact Artifact.checkTieredFromInput_pins accepted
  · obtain ⟨receipt, accepted, rfl⟩ := passed_map hr
    exact Artifact.checkFromInput_pins accepted

theorem verify_certified
    (h : verify statement artifact limits pins = .ok checked) :
    certify artifact limits pins = .ok ⟨statement, checked⟩ := by
  unfold verify at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨⟨actual, proof⟩, issued, rest⟩ := bind_ok h
  dsimp only at rest
  split at rest
  · rename_i eq
    subst actual
    cases rest
    exact issued
  · cases rest

variable {bytes : ByteArray} {address checker : Address}

theorem verifyBytes_certified
    (h : verifyBytes bytes artifact limits pins = .ok ⟨statement, checked⟩) :
    Statement.decode bytes = .ok statement ∧ certify artifact limits pins = .ok ⟨statement, checked⟩ := by
  unfold verifyBytes at h
  obtain ⟨parsed, decoded, h⟩ := bind_ok h
  obtain ⟨result, replay, h⟩ := bind_ok h
  cases h
  refine ⟨?_, verify_certified replay⟩
  cases eq : Statement.decode bytes <;> simp [eq, Except.mapError] at decoded
  exact congrArg Except.ok decoded

theorem verifyAddressed_certified
    (h : verifyAddressed address bytes artifact limits pins = .ok ⟨statement, checked⟩) :
    Address.admissionHash bytes = address ∧ Statement.decode bytes = .ok statement ∧
      certify artifact limits pins = .ok ⟨statement, checked⟩ := by
  unfold verifyAddressed at h
  split at h
  · rename_i eq
    exact ⟨eq_of_beq eq, verifyBytes_certified h⟩
  · cases h

theorem V2.issue_certified
    (h : V2.issue checker artifact limits pins = .ok (bytes, ⟨statement, checked⟩)) :
    certify artifact limits pins = .ok ⟨statement, checked⟩ ∧
    ∃ tag, V2.mainTag artifact limits checked = .ok tag ∧
      V2.frame checker artifact limits pins statement (if tag == 2 then artifact.main else none) =
        .ok bytes := by
  unfold V2.issue at h
  obtain ⟨⟨_, _⟩, issued, h⟩ := bind_ok h
  obtain ⟨tag, tagOk, h⟩ := bind_ok h
  obtain ⟨_, frameOk, h⟩ := bind_ok h
  cases h
  exact ⟨issued, tag, tagOk, frameOk⟩

private theorem bytes_eq {a b : ByteArray} (h : (a == b) = true) : a = b := by
  cases a
  cases b
  exact congrArg ByteArray.mk (eq_of_beq h)

theorem V2.verifyAddressed_issued
    (h : V2.verifyAddressed checker address bytes artifact limits pins =
      .ok ⟨statement, checked⟩) :
    Address.admissionHash bytes = address ∧
    (∃ hdr, V2.header checker limits pins = .ok hdr ∧ bytes.extract 0 hdr.size = hdr) ∧
    V2.issue checker artifact limits pins = .ok (bytes, ⟨statement, checked⟩) := by
  unfold V2.verifyAddressed at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i digest
  obtain ⟨hdr, hh, h⟩ := bind_ok h
  split at h
  case isFalse => cases h
  rename_i prefixOk
  obtain ⟨⟨actual, result⟩, issued, h⟩ := bind_ok h
  try dsimp only at h
  split at h
  case isFalse => cases h
  rename_i same
  cases h
  rw [← bytes_eq same] at issued
  exact ⟨eq_of_beq digest, ⟨hdr, hh, bytes_eq prefixOk⟩, issued⟩

/-- Pinning, authentication, complete input coverage and kernel fidelity
all refer to the same role table and the same accepted run. -/
def PinnedFidelity (V : Type u) [SetTheory V] (pins : RolePins)
    (checked : Checked statement artifact limits) : Prop :=
  let run := checked.run
  let p := run.prepared
  admitPinnedRoles pins p.table = .ok () ∧ Pinned pins p.table ∧
  Artifact.WholeCoverage artifact limits p ∧
  Authentic Address.admissionHash p.records p.blobs ∧
  Address.admissionHash p.binding.bytes = statement.bindingHash ∧
  Merkle.root (p.records.map Prod.fst).toArray = .ok (some statement.contentRoot) ∧
  ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
    LogicalFidelity V Address.admissionHash p.table p.pre (run.logicalRecords cs)
      p.blobs p.hints.lookup limits.fold run.logicalEnv ev ds ∧
    RecursorCoverage (streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
      p.blobs p.hints.lookup) (run.logicalRecords cs) ev ds run.logicalEnv ∧ run.tierReading cs

theorem certify_fidelity (V : Type u) [SetTheory V]
    (h : certify artifact limits pins = .ok ⟨statement, checked⟩) :
    PinnedFidelity V pins checked :=
  ⟨certify_admitPins h, pinned_of_admit (certify_admitPins h), checked.fidelity V⟩

theorem verifyAddressed_fidelity (V : Type u) [SetTheory V]
    (h : verifyAddressed address bytes artifact limits pins = .ok ⟨statement, checked⟩) :
    Address.admissionHash bytes = address ∧ Statement.decode bytes = .ok statement ∧
    PinnedFidelity V pins checked := by
  obtain ⟨digest, decoded, certified⟩ := verifyAddressed_certified h
  exact ⟨digest, decoded, certify_fidelity V certified⟩

theorem V2.verifyAddressed_fidelity (V : Type u) [SetTheory V]
    (h : V2.verifyAddressed checker address bytes artifact limits pins =
      .ok ⟨statement, checked⟩) :
    Address.admissionHash bytes = address ∧ pins ≠ .asBound ∧
    (∃ hdr, V2.header checker limits pins = .ok hdr ∧ bytes.extract 0 hdr.size = hdr) ∧
    V2.issue checker artifact limits pins = .ok (bytes, ⟨statement, checked⟩) ∧
    PinnedFidelity V pins checked := by
  obtain ⟨digest, header, issued⟩ := V2.verifyAddressed_issued h
  refine ⟨digest, ?_, header, issued, certify_fidelity V (V2.issue_certified issued).1⟩
  rintro rfl
  obtain ⟨_, bad, _⟩ := header
  cases bad

/-- The conditional CLI branch can issue a certified statement only
when the fold's list of user axioms is empty. -/
theorem conditional_fidelity (V : Type u) [SetTheory V]
    {receipt : Artifact.ReceiptConditional artifact limits}
    (h : Artifact.checkConditional artifact limits pins = .ok receipt)
    (none : receipt.axioms = [])
    (derived : statementOf artifact limits (.logical (receipt.toReceipt none)) = .ok statement) :
    PinnedFidelity V pins (⟨.logical (receipt.toReceipt none), derived⟩ :
      Checked statement artifact limits) := by
  have pass := Artifact.checkConditional_pins h
  exact ⟨pass, pinned_of_admit pass, Checked.fidelity V _⟩

theorem conditionalTiered_fidelity (V : Type u) [SetTheory V]
    {receipt : Artifact.TierReceiptConditional artifact limits}
    (h : Artifact.checkTieredConditional artifact limits pins = .ok receipt)
    (none : receipt.axioms = [])
    (derived : statementOf artifact limits (.tiered (receipt.toTierReceipt none)) = .ok statement) :
    PinnedFidelity V pins (⟨.tiered (receipt.toTierReceipt none), derived⟩ :
      Checked statement artifact limits) := by
  have pass := Artifact.checkTieredConditional_pins h
  exact ⟨pass, pinned_of_admit pass, Checked.fidelity V _⟩

end Ix.HostAdmission

#guard_kernel_axioms Ix.HostAdmission.certify_fidelity [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.HostAdmission.verifyAddressed_fidelity [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.HostAdmission.V2.verifyAddressed_fidelity [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.HostAdmission.conditional_fidelity [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.HostAdmission.conditionalTiered_fidelity [propext, Classical.choice, Quot.sound]

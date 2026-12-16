import Ix.RoleBinding.Artifact
import Ix.RoleBinding.ArtifactOrderTheorems
import IxCK.Kernel.Admission.Reference

/-! Target-model exports of the receipt's actual certified run. These do
not establish Source value preservation or a host claim commitment. -/
namespace Ix.RoleBinding.Artifact

theorem Receipt.strongModel (V : Type u) [Ix.Kernel.SetTheory V]
    {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits} (receipt : Receipt artifact limits) :
    Nonempty (Ix.Kernel.Cached.StrongModel V receipt.target) := by
  obtain ⟨_, _, _, checked⟩ := Ix.Kernel.Admission.checkBytesWith_checkDecls receipt.checked
  exact Ix.Kernel.Cached.checkDecls_strongModel_cfg V checked

theorem Receipt.authentic {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (receipt : Receipt artifact limits) :
    Ix.Kernel.Admission.Authentic Address.admissionHash receipt.prepared.records receipt.prepared.blobs ∧
      Address.admissionHash receipt.prepared.binding.bytes = receipt.prepared.binding.address :=
  Ix.Kernel.Admission.checkBytesWith_authentic receipt.checked

/-- A conditional receipt that lists no user axiom has the certified receipt's
model: it is that receipt (`ReceiptConditional.toReceipt`, T1). One that lists
some has no model claimed. -/
theorem ReceiptConditional.strongModel_of_nil (V : Type u) [Ix.Kernel.SetTheory V]
    {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (receipt : ReceiptConditional artifact limits) (noAxioms : receipt.axioms = []) :
    Nonempty (Ix.Kernel.Cached.StrongModel V receipt.target) :=
  (receipt.toReceipt noAxioms).strongModel V

private theorem prepareFor_preludePinned {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} {requested : Option (Array Address)}
    {p : Prepared} (h : prepareFor artifact limits requested = .ok p) :
    ∃ committedTable,
      Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
      (∀ r ∈ Ix.Kernel.preludeShape.flatten,
        p.table.addressOf? r = committedTable.addressOf? r) ∧
      p.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable := by
  unfold prepareFor at h
  cases hp : prepareRecordsFor artifact limits requested with
  | error e => simp [hp, bind, Except.bind] at h
  | ok input =>
    simp only [hp, bind, Except.bind] at h
    cases hw : (Ix.Kernel.Admission.prepareWith Address.admissionHash input.prepared.binding
        input.prepared.pre limits input.prepared.records input.prepared.blobs
        input.prepared.hints.lookup).mapError Error.admission with
    | error e => simp [hw] at h
    | ok pair =>
      obtain ⟨ev, ds⟩ := pair
      simp only [hw] at h
      cases hev : checkEvidence input.prepared.table ev ds with
      | error e => simp [hev] at h
      | ok u =>
        simp only [hev, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨committedTable, _, hdef, _, hEqAddr, hpin, -⟩ := prepareRecordsFor_preludePinned hp
        exact ⟨committedTable, hdef, hEqAddr, hpin⟩

/-- **Prelude-role pinning for any certified `Receipt` (`IX-12`)**: every prelude role
bound by the artifact's role table agrees with the committed default role table. -/
theorem Receipt.preludePinned {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (receipt : Receipt artifact limits) :
    ∃ committedTable,
      Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
      (∀ r ∈ Ix.Kernel.preludeShape.flatten,
        receipt.prepared.table.addressOf? r = committedTable.addressOf? r) ∧
      receipt.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable :=
  prepareFor_preludePinned receipt.preparedFrom

/-- **Prelude-role pinning for any certified `OrderedReceipt` (`IX-12`)**. -/
theorem OrderedReceipt.preludePinned {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {order : Array Address} (receipt : OrderedReceipt artifact limits order) :
    ∃ committedTable,
      Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
      (∀ r ∈ Ix.Kernel.preludeShape.flatten,
        receipt.prepared.table.addressOf? r = committedTable.addressOf? r) ∧
      receipt.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable :=
  prepareFor_preludePinned receipt.preparedFrom

private theorem admitPins_ok {p : Prepared} {pins : Ix.Kernel.Admission.RolePins}
    (h : p.admitPins pins = .ok ()) :
    Ix.Kernel.Admission.admitPinnedRoles pins p.table = .ok () := by
  unfold Prepared.admitPins at h
  cases ha : Ix.Kernel.Admission.admitPinnedRoles pins p.table with
  | error e => rw [ha] at h; cases h
  | ok u => rfl

private theorem checkFromInput_admitPins_ok {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {input : PreparedRecords} {hinput : prepareRecords artifact limits = .ok input}
    {pins : Ix.Kernel.Admission.RolePins} {receipt : Receipt artifact limits}
    (h : checkFromInput artifact limits input hinput pins = .ok receipt) :
    Ix.Kernel.Admission.admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkFromInput at h
  split at h
  · cases h
  · rename_i w _
    split at h
    · cases h
    · rename_i hpins
      split at h
      · cases h
      · have hEq : w.prepared = receipt.prepared :=
          Except.ok.inj (congrArg (Except.map Receipt.prepared) h)
        rw [← hEq]
        exact admitPins_ok hpins

private theorem check_admitPins_ok {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {pins : Ix.Kernel.Admission.RolePins} {receipt : Receipt artifact limits}
    (h : check artifact limits pins = .ok receipt) :
    Ix.Kernel.Admission.admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold check at h
  split at h
  · cases h
  · exact checkFromInput_admitPins_ok h

private theorem checkAtFromInput_admitPins_ok {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {order : Array Address} {input : PreparedRecords}
    {hinput : prepareRecordsAt artifact limits order = .ok input}
    {pins : Ix.Kernel.Admission.RolePins} {receipt : OrderedReceipt artifact limits order}
    (h : checkAtFromInput artifact limits order input hinput pins = .ok receipt) :
    Ix.Kernel.Admission.admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkAtFromInput at h
  split at h
  · cases h
  · rename_i w _
    split at h
    · cases h
    · rename_i hpins
      split at h
      · cases h
      · have hEq : w.prepared = receipt.prepared :=
          Except.ok.inj (congrArg (Except.map OrderedReceipt.prepared) h)
        rw [← hEq]
        exact admitPins_ok hpins

private theorem checkAt_admitPins_ok {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {order : Array Address} {pins : Ix.Kernel.Admission.RolePins}
    {receipt : OrderedReceipt artifact limits order}
    (h : checkAt artifact limits order pins = .ok receipt) :
    Ix.Kernel.Admission.admitPinnedRoles pins receipt.prepared.table = .ok () := by
  unfold checkAt at h
  split at h
  · cases h
  · exact checkAtFromInput_admitPins_ok h

/-- **Default-table role-pinning soundness for `Artifact.check` under `.committed` (`IX-17` / `IX-56`)**:
an accepted artifact receipt binds every pinned role identically to `Reader.defaultTable` (or leaves it unbound). -/
theorem check_pinned_committed {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {receipt : Receipt artifact limits}
    (h : check artifact limits .committed = .ok receipt) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧ receipt.prepared.table.PinnedTo d :=
  Ix.Kernel.Admission.admitPinnedRoles_committed (check_admitPins_ok h)

/-- **Trust-anchor role-pinning soundness for `Artifact.check` under `.trustAnchors` (`IX-17` / `IX-56`)**. -/
theorem check_pinned_trustAnchors {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {receipt : Receipt artifact limits}
    (h : check artifact limits .trustAnchors = .ok receipt) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧
      receipt.prepared.table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d :=
  Ix.Kernel.Admission.admitPinnedRoles_trustAnchors (check_admitPins_ok h)

/-- **Default-table role-pinning soundness for `Artifact.checkAt` under `.committed` (`IX-17` / `IX-56`)**. -/
theorem checkAt_pinned_committed {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {order : Array Address} {receipt : OrderedReceipt artifact limits order}
    (h : checkAt artifact limits order .committed = .ok receipt) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧ receipt.prepared.table.PinnedTo d :=
  Ix.Kernel.Admission.admitPinnedRoles_committed (checkAt_admitPins_ok h)

/-- **Trust-anchor role-pinning soundness for `Artifact.checkAt` under `.trustAnchors` (`IX-17` / `IX-56`)**. -/
theorem checkAt_pinned_trustAnchors {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {order : Array Address} {receipt : OrderedReceipt artifact limits order}
    (h : checkAt artifact limits order .trustAnchors = .ok receipt) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧
      receipt.prepared.table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d :=
  Ix.Kernel.Admission.admitPinnedRoles_trustAnchors (checkAt_admitPins_ok h)

end Ix.RoleBinding.Artifact

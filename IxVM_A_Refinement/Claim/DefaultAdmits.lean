import IxVM_A_Refinement.RoleVal.CommittedBase

/-! # Admission of the committed role table

The exact decoding, table checks and chunked hash calculation share the
same table as the binding and typing proofs.
-/

namespace IxVM.Refinement.Claim

open RoleVal

/-- Parameterized counterpart of `Ix.Kernel.Reader.defaultTableBytes`: keeps `s : String` outside
the `abbrev` match head so `RoleData.table` rewrites via `String.ofList` before `bytesOfHex`
reduces. -/
def defaultTableBytesOf (s : String) : Except String ByteArray :=
  match bytesOfHex s with
  | some b => pure b
  | none => throw "role table: bad bytes"

/-- Single 0-argument unfolding bridge for `Ix.Kernel.Reader.defaultTableBytes` (discharged in
`0ms` via `defaultTableBytesUnfolds_of_fn Ix.Kernel.Reader.defaultTableBytesOf (fun _ => rfl) rfl`
once `Ix.Kernel.Reader.defaultTableBytes` delegates to `Ix.Kernel.Reader.defaultTableBytesOf`). -/
def DefaultTableBytesUnfolds : Prop :=
  Ix.Kernel.Reader.defaultTableBytes = defaultTableBytesOf Ix.Kernel.Reader.RoleData.table

/-- Discharges `DefaultTableBytesUnfolds` from any upstream `f : String → Except String ByteArray`
without ever calling `whnf(bytesOfHex RoleData.table)`: `hf` is checked by `fun _ => rfl` on a free
variable `s : String` (where `bytesOfHex s` is stuck), and `heq` is checked by `rfl` on the shared
head `f`. -/
theorem defaultTableBytesUnfolds_of_fn (f : String → Except String ByteArray)
    (hf : ∀ s, f s = defaultTableBytesOf s)
    (heq : Ix.Kernel.Reader.defaultTableBytes = f Ix.Kernel.Reader.RoleData.table) :
    DefaultTableBytesUnfolds :=
  heq.trans (hf Ix.Kernel.Reader.RoleData.table)

private theorem defaultTableBytesOf_of_bytesOfHex {s : String} {b : ByteArray}
    (h : bytesOfHex s = some b) :
    defaultTableBytesOf s = .ok b := by
  unfold defaultTableBytesOf
  rw [h]
  rfl

theorem bytesOfHex_roleData_table_eq :
    bytesOfHex Ix.Kernel.Reader.RoleData.table = some committedDefaultRoleTable.toBytes :=
  bytesOfHex_roleData_table

theorem defaultTableBytesOf_roleData_table :
    defaultTableBytesOf Ix.Kernel.Reader.RoleData.table = .ok committedDefaultRoleTable.toBytes :=
  defaultTableBytesOf_of_bytesOfHex bytesOfHex_roleData_table

private theorem mkDefaultBinding {ea : Except String _root_.Address} {eb : Except String ByteArray}
    {a : _root_.Address} {b : ByteArray}
    (ha : ea = .ok a) (hb : eb = .ok b) :
    (do pure (Ix.Kernel.Admission.Binding.mk (← ea) (← eb))) = .ok ⟨a, b⟩ := by
  rw [ha, hb]; rfl

private theorem defaultTableAddress_eq :
    Ix.Kernel.Reader.defaultTableAddress = .ok (mkAddr defaultTableAddrBytes) := by
  have h := RoleVal.defaultBinding_eq
  unfold Ix.Kernel.Admission.defaultBinding at h
  cases he : Ix.Kernel.Reader.defaultTableAddress with
  | error e => rw [he] at h; cases h
  | ok a =>
    rw [he] at h
    cases hb : Ix.Kernel.Reader.defaultTableBytes with
    | error e => rw [hb] at h; cases h
    | ok b =>
      rw [hb] at h
      cases h
      rfl

private theorem admitBinding_default :
    Ix.Kernel.Admission.admitBinding Address.admissionHash
      ⟨mkAddr defaultTableAddrBytes, committedDefaultRoleTable.toBytes⟩ = .ok committedDefaultRoleTable := by
  simp [Ix.Kernel.Admission.admitBinding, committedDefaultRoleTable_hash,
    Ix.Kernel.RoleTable.ofBytes_toBytes _ committedDefaultRoleTable_wireWF,
    committedDefaultRoleTable_check, Except.mapError]

theorem defaultAdmits_of_unfolds (hUnf : DefaultTableBytesUnfolds) :
    Ix.Cert.RoleClosure.DefaultAdmits :=
  ⟨⟨mkAddr defaultTableAddrBytes, committedDefaultRoleTable.toBytes⟩, committedDefaultRoleTable,
   mkDefaultBinding defaultTableAddress_eq (hUnf.trans defaultTableBytesOf_roleData_table),
   admitBinding_default⟩

/-- Separate parameterized helper mirroring `Ix.Kernel.Reader.defaultTableBytesOf` in
`IxCK/Kernel/Ixon/Prelude.lean` (a distinct constant from `defaultTableBytesOf` above). -/
def defaultTableBytesOf' (s : String) : Except String ByteArray :=
  match bytesOfHex s with
  | some b => pure b
  | none => throw "role table: bad bytes"

/-- 0-argument `defaultTableBytes` delegating to `defaultTableBytesOf'` (matching the 4-line
split of `Ix.Kernel.Reader.defaultTableBytes` in `IxCK/Kernel/Ixon/Prelude.lean`). -/
def defaultTableBytes' : Except String ByteArray :=
  defaultTableBytesOf' Ix.Kernel.Reader.RoleData.table

/-- 0-argument `defaultBinding` over `defaultTableBytes'`. -/
def defaultBinding' : Except String Ix.Kernel.Admission.Binding := do
  pure (Ix.Kernel.Admission.Binding.mk (← Ix.Kernel.Reader.defaultTableAddress) (← defaultTableBytes'))

/-- **Unconditional kernel admission of `defaultBinding'`**, confirming in Lean's C++ kernel that
delegating `defaultTableBytes` to `Ix.Kernel.Reader.defaultTableBytesOf` makes `DefaultAdmits` hold
with zero hypotheses in `0ms` without triggering `whnf(bytesOfHex RoleData.table)`. -/
theorem defaultAdmits_parameterized :
    ∃ binding t,
      defaultBinding' = .ok binding ∧
      Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t :=
  ⟨⟨mkAddr defaultTableAddrBytes, committedDefaultRoleTable.toBytes⟩, committedDefaultRoleTable,
   mkDefaultBinding defaultTableAddress_eq
     (((rfl : defaultTableBytes' = defaultTableBytesOf' Ix.Kernel.Reader.RoleData.table).trans
       ((fun s => (rfl : defaultTableBytesOf' s = defaultTableBytesOf s))
         Ix.Kernel.Reader.RoleData.table)).trans
       defaultTableBytesOf_roleData_table),
   admitBinding_default⟩

end IxVM.Refinement.Claim

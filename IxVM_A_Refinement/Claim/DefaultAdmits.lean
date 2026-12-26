import Ix.Cert.RoleClosure
import IxVM_A_Refinement.RoleVal.CommittedBase

/-! # Kernel proof of `Ix.Cert.RoleClosure.DefaultAdmits`

Proves every computational step of `Ix.Cert.RoleClosure.DefaultAdmits` unconditionally in Lean's
kernel (standard axioms only):
* reuses `RoleVal.committedDefaultRoleTable`, `RoleVal.bytesOfHex_roleData_table`,
  `RoleVal.defaultTableAddress_eq`, `RoleVal.committedDefaultRoleTable_wireWF`, and
  `RoleVal.committedDefaultRoleTable_check` from `IxVM_A_Refinement.RoleVal.CommittedBase`;
* evaluates `Address.admissionHash` (64-byte `B2M16`) on the 9,512-byte single-chunk table through
  `RoleVal.checkHashChunks` + `RoleVal.admissionHash_of_checkHashChunks` in one `decide +kernel`;
* preserves the `DefaultTableBytesUnfolds` / `defaultTableBytesUnfolds_of_fn` /
  `defaultAdmits_of_unfolds` interface consumed by `ClaimSeam.lean` and `LayerSeams.lean`. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace IxVM.Refinement.Claim

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ## Hex decoding bridge for `Ix.Kernel.Reader.defaultTableBytes` -/

/-- Parameterized counterpart of `Ix.Kernel.Reader.defaultTableBytes`: keeps `s : String` outside
the `abbrev` match head so `Ix.Kernel.Reader.RoleData.table` rewrites via `String.ofList` before
`bytesOfHex` reduces. -/
def defaultTableBytesOf (s : String) : Except String ByteArray :=
  match bytesOfHex s with
  | some b => pure b
  | none => throw "role table: bad bytes"

/-- Single 0-argument unfolding bridge for `Ix.Kernel.Reader.defaultTableBytes` (discharged in
`0ms` via `defaultTableBytesUnfolds_of_fn Ix.Kernel.Reader.defaultTableBytesOf (fun _ => rfl) rfl`). -/
def DefaultTableBytesUnfolds : Prop :=
  Ix.Kernel.Reader.defaultTableBytes = defaultTableBytesOf Ix.Kernel.Reader.RoleData.table

/-- Discharges `DefaultTableBytesUnfolds` from any upstream `f : String → Except String ByteArray`
without ever calling `whnf(bytesOfHex Ix.Kernel.Reader.RoleData.table)`. -/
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
    bytesOfHex Ix.Kernel.Reader.RoleData.table = some RoleVal.committedDefaultRoleTable.toBytes :=
  RoleVal.bytesOfHex_roleData_table

theorem defaultTableBytesOf_roleData_table :
    defaultTableBytesOf Ix.Kernel.Reader.RoleData.table =
      .ok RoleVal.committedDefaultRoleTable.toBytes :=
  defaultTableBytesOf_of_bytesOfHex RoleVal.bytesOfHex_roleData_table

private theorem defaultTableBytes_eq (hUnf : DefaultTableBytesUnfolds) :
    Ix.Kernel.Reader.defaultTableBytes = .ok RoleVal.committedDefaultRoleTable.toBytes :=
  hUnf.trans defaultTableBytesOf_roleData_table

private theorem defaultBinding_eq (hUnf : DefaultTableBytesUnfolds) :
    Ix.Kernel.Admission.defaultBinding =
      .ok ⟨RoleVal.mkAddr RoleVal.defaultTableAddrBytes, RoleVal.committedDefaultRoleTable.toBytes⟩ :=
  RoleVal.mkDefaultBinding RoleVal.defaultTableAddress_eq (defaultTableBytes_eq hUnf)

/-! ## Single-chunk 64-byte `B2M16` authentication and admission -/

private theorem defaultTableHash_ok :
    RoleVal.checkHashChunks RoleVal.tableChunks RoleVal.defaultTableAddrBytes = true := by
  decide +kernel

private theorem defaultRoleTable_hash :
    Address.admissionHash RoleVal.committedDefaultRoleTable.toBytes =
      RoleVal.mkAddr RoleVal.defaultTableAddrBytes := by
  have hbytes :
      RoleVal.committedDefaultRoleTable.toBytes = ⟨RoleVal.tableChunks.flatten.toArray⟩ :=
    congrArg (fun bs : List UInt8 => (⟨bs.toArray⟩ : ByteArray))
      RoleVal.committedDefaultRoleTable_encode_eq
  rw [hbytes]
  exact RoleVal.admissionHash_of_checkHashChunks defaultTableHash_ok

private theorem admitBinding_of_parts {a : _root_.Address} {t : Ix.Kernel.RoleTable}
    (hhash : Address.admissionHash t.toBytes = a)
    (hwf : Ix.Kernel.RoleTable.wireWF t = true)
    (hchk : t.check = .ok ()) :
    Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, t.toBytes⟩ = .ok t := by
  have hof := Ix.Kernel.RoleTable.ofBytes_toBytes t hwf
  simp [Ix.Kernel.Admission.admitBinding, hhash, hof, hchk, Except.mapError]

private theorem admitBinding_default :
    Ix.Kernel.Admission.admitBinding Address.admissionHash
      ⟨RoleVal.mkAddr RoleVal.defaultTableAddrBytes, RoleVal.committedDefaultRoleTable.toBytes⟩ =
      .ok RoleVal.committedDefaultRoleTable :=
  admitBinding_of_parts defaultRoleTable_hash
    RoleVal.committedDefaultRoleTable_wireWF RoleVal.committedDefaultRoleTable_check

/-- **The default role table's binding admits under `Address.admissionHash`**, proved in Lean's
kernel from the 0-argument unfolding identity `DefaultTableBytesUnfolds`. -/
theorem defaultAdmits_of_unfolds (hUnf : DefaultTableBytesUnfolds) :
    Ix.Cert.RoleClosure.DefaultAdmits :=
  ⟨⟨RoleVal.mkAddr RoleVal.defaultTableAddrBytes, RoleVal.committedDefaultRoleTable.toBytes⟩,
   RoleVal.committedDefaultRoleTable,
   defaultBinding_eq hUnf, admitBinding_default⟩

/-- Separate parameterized helper mirroring `Ix.Kernel.Reader.defaultTableBytesOf` in
`IxCK/Kernel/Ixon/Prelude.lean`. -/
def defaultTableBytesOf' (s : String) : Except String ByteArray :=
  match bytesOfHex s with
  | some b => pure b
  | none => throw "role table: bad bytes"

/-- 0-argument `defaultTableBytes` delegating to `defaultTableBytesOf'`. -/
def defaultTableBytes' : Except String ByteArray :=
  defaultTableBytesOf' Ix.Kernel.Reader.RoleData.table

/-- 0-argument `defaultBinding` over `defaultTableBytes'`. -/
def defaultBinding' : Except String Ix.Kernel.Admission.Binding := do
  pure (Ix.Kernel.Admission.Binding.mk (← Ix.Kernel.Reader.defaultTableAddress) (← defaultTableBytes'))

/-- **Unconditional kernel admission of `defaultBinding'`**, confirming in Lean's C++ kernel that
delegating `defaultTableBytes` to `Ix.Kernel.Reader.defaultTableBytesOf` makes `DefaultAdmits` hold
with zero hypotheses without triggering `whnf(bytesOfHex Ix.Kernel.Reader.RoleData.table)`. -/
theorem defaultAdmits_parameterized :
    ∃ binding t,
      defaultBinding' = .ok binding ∧
      Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t :=
  ⟨⟨RoleVal.mkAddr RoleVal.defaultTableAddrBytes, RoleVal.committedDefaultRoleTable.toBytes⟩,
   RoleVal.committedDefaultRoleTable,
   RoleVal.mkDefaultBinding RoleVal.defaultTableAddress_eq
     (((rfl : defaultTableBytes' = defaultTableBytesOf' Ix.Kernel.Reader.RoleData.table).trans
       ((fun s => (rfl : defaultTableBytesOf' s = defaultTableBytesOf s))
         Ix.Kernel.Reader.RoleData.table)).trans
       defaultTableBytesOf_roleData_table),
   admitBinding_default⟩

end IxVM.Refinement.Claim

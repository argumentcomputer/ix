import IxCK.Kernel.Admission.Theorems
import IxCK.Fixtures.ByteAdmissionCore

/-! Byte admission: the byte stage (batch limits, key uniqueness, address
authentication, canonical decoding) of the
certified entry `Ix.Kernel.Admission.checkBytes`, and that entry's verdicts on
the shared Ixon record fixtures, sealed under the kernel-side fixture hash
(`Tests.Ix.Kernel.Authentic.fixtureHash`). The executable definitions and
compiled runtime checks live in `IxCK.Fixtures.ByteAdmissionCore`; this module
re-exports them alongside the theorem-instantiation examples below. -/

open Tests.Ix.Kernel.IxonFixtures Tests.Ix.Kernel.Codec Tests.Ix.Kernel.Authentic

namespace Tests.Ix.Kernel.ByteAdmission

open Ix.Kernel.Admission

example (V : Type) [Ix.Kernel.SetTheory V] {env : Ix.Kernel.Env .anon}
    (h : checkBytes fixtureHash binding limits (sealed separatedFalse) [] = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  checkBytes_has_model V h

example {constants : List (Address × Ixon.Constant)} {records : Records}
    (h : Ix.Kernel.Admission.RecordsRead limits records constants) : records = encode constants :=
  h.encode

example {hash : ByteArray → Address} {b : Binding} {records : Records}
    {blobs : List (Address × ByteArray)}
    {env : Ix.Kernel.Env .anon} (h : checkBytes hash b limits records blobs = .ok env) :
    (records.map Prod.fst).Nodup ∧ (blobs.map Prod.fst).Nodup := by
  obtain ⟨_, _, _, _, _, keys, _⟩ := checkBytes_reading h
  exact keys

example {hash : ByteArray → Address} {b : Binding} {records : Records}
    {blobs : List (Address × ByteArray)}
    {env : Ix.Kernel.Env .anon} (h : checkBytes hash b limits records blobs = .ok env) :
    (∀ entry ∈ records, entry.1 = hash entry.2) ∧ ∀ entry ∈ blobs, entry.1 = hash entry.2 :=
  (checkBytes_authentic h).1

example {hash : ByteArray → Address} {b : Binding} {records : Records}
    {blobs : List (Address × ByteArray)}
    {env : Ix.Kernel.Env .anon} (h : checkBytes hash b limits records blobs = .ok env) :
    ∃ t, Ix.Kernel.RoleTable.ofBytes b.bytes = some t ∧ t.check = .ok () ∧ hash b.bytes = b.address := by
  obtain ⟨t, ht⟩ := checkBytes_binding h
  exact ⟨t, (Ix.Kernel.RoleTable.ofBytes_eq_some_iff _ _).mpr ht.canonical, ht.wellFormed, ht.authentic⟩

example {hash : ByteArray → Address} {b : Binding} {records : Records}
    {blobs : List (Address × ByteArray)}
    {env : Ix.Kernel.Env .anon} (h : checkBytes hash b limits records blobs = .ok env) :
    ∃ constants, Ix.Kernel.Admission.RecordsRead limits records constants ∧
      ∀ entry ∈ constants, entry.1 = hash (Ixon.serConstant entry.2) := by
  obtain ⟨_, _, _, _, _, _, _, constants, _, reading, hashed, _⟩ := checkBytes_reading h
  exact ⟨constants, reading, hashed⟩

example {hash : ByteArray → Address} {b : Binding} {records : Records}
    {blobs : List (Address × ByteArray)}
    {env : Ix.Kernel.Env .anon} (h : checkBytes hash b limits records blobs = .ok env) :
    ∃ constants, Ix.Kernel.Admission.RecordsRead limits records constants ∧
      Ix.Kernel.Admission.resourceUnits constants ≤
        2 * limits.maxTotalBytes + limits.maxRecords * limits.maxRecordUnivNodes :=
  checkBytes_resources h

end Tests.Ix.Kernel.ByteAdmission

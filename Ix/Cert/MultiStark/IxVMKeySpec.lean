import Ix.Cert.MultiStark.IxVMKey
import Ix.Cert.MultiStark.KeyOfPlanSpec

/-! # The facts of the IxVM key of a certificate

`formalKeyOfCert_spec`: for a certificate built by `buildExported`, the callable numbering `id`
it groups by agrees with `callableIndexOf` of its bytecode wherever it succeeds (`buildExported_id`),
`IxVM_A.entry` has number `entryIndex`, and the key satisfies `PlanKeyFacts` with `cert.plan`,
which includes the refinement of
`lowerFullSystem (callableIndexOf _) cert.plan fixedMaps romWidths 2 true 3 .vectorized` by the
key graph.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.Optimized
open Cryptix.CertiFRI.P3.Wire (Key)

theorem buildIdOf_ok {bc : Bytecode IxVM_A.F} {x : String} {n : Nat}
    (h : buildIdOf bc x = .ok n) : n = callableIndexOf bc x := by
  unfold buildIdOf at h
  split at h
  · cases h; rfl
  · cases h

/-- The callable numbering of a certificate built by `buildExported` is `buildIdOf` of the depth
bytecode of the execution export. -/
theorem buildExported_id {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    (h : buildExported groups = .ok ⟨id, cert⟩) :
    ∃ ex, IxVM_A.source.exportExecution [IxVM_A.entry] = .ok ex ∧
      id = buildIdOf (certBytecode cert ex) := by
  unfold buildExported at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i ex hex
  refine ⟨ex, hex, ?_⟩
  repeat (split at h <;> (try (cases h; done)))
  all_goals (cases h; rfl)

/-- **The IxVM key of a certificate built by `buildExported`, and its facts**: the callable
numbering `id` of the certificate agrees with `callableIndexOf` of the certificate's bytecode
wherever it succeeds, `IxVM_A.entry` has number `entryIndex`, the key commits to fixed traces, and the
key satisfies `PlanKeyFacts`
with `cert.plan`, the fixed-map metadata and the ROM widths of the bytecode. -/
theorem formalKeyOfCert_spec {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    {ex : Execution.Export IxVM_A.F} {key : Key}
    (hb : buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM_A.source.exportExecution [IxVM_A.entry] = .ok ex)
    (hk : formalKeyOfCert cert ex = .ok key) :
    (∀ x n, id x = .ok n → n = callableIndexOf (certBytecode cert ex) x) ∧
      callableIndexOf (certBytecode cert ex) IxVM_A.entry = entryIndex ∧
      key.preprocessedCommit.isSome = true ∧
      ∃ fixedMaps, fixedMapsOf (certBytecode cert ex) = .ok fixedMaps ∧
        PlanKeyFacts key cert.plan (callableIndexOf (certBytecode cert ex)) fixedMaps
          (romWidthsOfPlan (certBytecode cert ex) cert.plan) := by
  obtain ⟨ex', hex', hid⟩ := buildExported_id hb
  rw [hex] at hex'
  cases hex'
  obtain ⟨hentry, hkp, hc⟩ := formalKeyOfCert_ok hk
  exact ⟨fun x n h => buildIdOf_ok (hid ▸ h), hentry, hc, keyOfPlan_spec hkp⟩

end Ix.Cert.MultiStark.FormalKey

/--
info: 'Ix.Cert.MultiStark.FormalKey.formalKeyOfCert_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.FormalKey.formalKeyOfCert_spec

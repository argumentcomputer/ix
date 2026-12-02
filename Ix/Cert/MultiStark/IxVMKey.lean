import Ix.Cert.MultiStark.KeyOfPlan
import IxVM.CompiledCert

/-! # The IxVM verifying key computed from a compiled certificate

`formalKeyOfCert cert ex` is the verifying key of the batch backend for the certified grouping
plan `cert.plan` of `IxVM.source` (`keyOfPlan`), where `ex` is the execution export of
`IxVM.source` at `IxVM.entry`, from which `CompiledCert.build` takes its bytecode: the depth
bytecode `Trace.depthBytecode cert.cfg ex.bytecode` (`certBytecode`). The callable numbering is
that bytecode's (`callableIndexOf`), and the computation fails closed unless `IxVM.entry` has
number `entryIndex`.

`formalKeyOfCert_spec`: for a certificate built by `CompiledCert.build`, the callable numbering
`id` it groups by agrees with `callableIndexOf` wherever it succeeds, `IxVM.entry` has number
`entryIndex`, and the key satisfies `PlanKeyFacts` with `cert.plan`, which includes the
refinement of `lowerFullSystem (callableIndexOf _) cert.plan fixedMaps romWidths 2 true 3
.vectorized` by the key graph.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.Optimized
open CertiFri.P3.Wire (Key)

/-- The callable number of `IxVM.entry` in the pinned IxVM key. -/
def entryIndex : Nat := 0

/-- The bytecode `CompiledCert.build` takes callable numbers from: the depth bytecode of the
execution export `ex`. -/
def certBytecode {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (ex : Execution.Export IxVM.F) : Bytecode IxVM.F :=
  Trace.depthBytecode cert.cfg ex.bytecode

/-- The callable numbering `CompiledCert.build` groups by: positions among the callables of `bc`,
failing for an unknown name. -/
def buildIdOf (bc : Bytecode IxVM.F) (name : String) : Except String Nat :=
  if (callableNamesOf bc).contains name then pure ((callableNamesOf bc).idxOf name)
  else throw s!"unknown grouped callable {name}"

theorem buildIdOf_ok {bc : Bytecode IxVM.F} {x : String} {n : Nat}
    (h : buildIdOf bc x = .ok n) : n = callableIndexOf bc x := by
  unfold buildIdOf at h
  split at h
  · cases h; rfl
  · cases h

/-- **The IxVM verifying key of a compiled certificate**, failing closed unless `IxVM.entry` has
callable number `entryIndex` or `keyOfPlan` fails. -/
def formalKeyOfCert {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (ex : Execution.Export IxVM.F) : Except String Key :=
  let bc := certBytecode cert ex
  if callableIndexOf bc IxVM.entry = entryIndex then keyOfPlan bc (callableIndexOf bc) cert.plan
  else .error s!"IxVM.entry is not callable {entryIndex}"

/-- The callable numbering of a certificate built by `CompiledCert.build` is `buildIdOf` of the
depth bytecode of the execution export. -/
theorem build_id {groups : List (String × List String)} {pk : Bool}
    {id : String → Except String Nat} {cert : IxVM.CompiledCert id}
    (h : IxVM.CompiledCert.build groups pk = .ok ⟨id, cert⟩) :
    ∃ ex, IxVM.source.exportExecution [IxVM.entry] = .ok ex ∧
      id = buildIdOf (certBytecode cert ex) := by
  unfold IxVM.CompiledCert.build at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i ex hex
  refine ⟨ex, hex, ?_⟩
  repeat (split at h <;> (try (cases h; done)))
  all_goals (cases h; rfl)

/-- **The IxVM key of a built certificate and its facts**: the callable numbering `id` of the
certificate agrees with `callableIndexOf` of the certificate's bytecode wherever it succeeds,
`IxVM.entry` has number `entryIndex`, and the key satisfies `PlanKeyFacts` with `cert.plan`, the
fixed-map metadata and the ROM widths of the bytecode. -/
theorem formalKeyOfCert_spec {groups : List (String × List String)} {pk : Bool}
    {id : String → Except String Nat} {cert : IxVM.CompiledCert id}
    {ex : Execution.Export IxVM.F} {key : Key}
    (hb : IxVM.CompiledCert.build groups pk = .ok ⟨id, cert⟩)
    (hex : IxVM.source.exportExecution [IxVM.entry] = .ok ex)
    (hk : formalKeyOfCert cert ex = .ok key) :
    (∀ x n, id x = .ok n → n = callableIndexOf (certBytecode cert ex) x) ∧
      callableIndexOf (certBytecode cert ex) IxVM.entry = entryIndex ∧
      ∃ fixedMaps, fixedMapsOf (certBytecode cert ex) = .ok fixedMaps ∧
        PlanKeyFacts key cert.plan (callableIndexOf (certBytecode cert ex)) fixedMaps
          (romWidthsOfPlan (certBytecode cert ex) cert.plan) := by
  obtain ⟨ex', hex', hid⟩ := build_id hb
  rw [hex] at hex'
  cases hex'
  unfold formalKeyOfCert at hk
  dsimp only at hk
  split at hk
  · rename_i hentry
    exact ⟨fun x n h => buildIdOf_ok (hid ▸ h), hentry, keyOfPlan_spec hk⟩
  · cases hk

end Ix.Cert.MultiStark.FormalKey

#print axioms Ix.Cert.MultiStark.FormalKey.formalKeyOfCert_spec

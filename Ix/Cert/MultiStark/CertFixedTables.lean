import Ix.Cert.MultiStark.IxVMKey
import Ix.Cert.MultiStark.KeyOfPlanSpec

/-! # The fixed traces of the IxVM key of a certificate

`formalKeyOfCert_fixedTableSem`: for the key `formalKeyOfCert cert ex` with pinned system `sys`,
and `T = fixedTrace sys tables` the fixed traces of the fixed tables of the certificate's bytecode
`bc = certBytecode cert ex`, the key commits to the root of `T` (or to nothing, when no lowered
fixed table has rows), and `T` satisfies `FixedTableSem` for the certificate's system
`Depth.system cert.cfg cert.prepared.system`, the callable numbering `callableIndexOf bc`, the
function circuits of `cert.plan` and the lowered fixed tables of `fixedMapsOf bc`.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec
open Cryptix.CertiFRI.P3.Wire (Key)

theorem formalKeyOfCert_fixedTableSem {id : String → Except String Nat}
    {cert : IxVM_A.CompiledCert id} {ex : Execution.Export IxVM_A.F} {key : Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hk : formalKeyOfCert cert ex = .ok key) (hsys : key.toPinnedSystem = some sys) :
    ∃ fixedMaps, fixedMapsOf (certBytecode cert ex) = .ok fixedMaps ∧
      (key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys
          (FixedTables.fixedTrace sys
            (fixedSourceOf ZMod.val (certBytecode cert ex)).fixedTables)] ∨
        (key.preprocessedCommit = none ∧
          ∀ (i : Nat) (hi : i < (lowerFixedTables (F := Fp) fixedMaps 2).length),
            ((lowerFixedTables (F := Fp) fixedMaps 2)[i]'hi).preprocessed.height = 0)) ∧
      FixedTableSem sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecode cert ex)).fixedTables)
        (Depth.system cert.cfg cert.prepared.system) (callableIndexOf (certBytecode cert ex))
        (lowerPlanFunctionsOrdered (callableIndexOf (certBytecode cert ex)) cert.plan).length
        (lowerFixedTables (F := Fp) fixedMaps 2) := by
  exact keyOfPlan_fixedTableSem (formalKeyOfCert_ok hk).2.1 hsys

/-- `formalKeyOfCert_fixedTableSem` for a key that commits to fixed traces: the commitment is the
root of `T`. -/
theorem formalKeyOfCert_fixedTableSem_of_isSome {id : String → Except String Nat}
    {cert : IxVM_A.CompiledCert id} {ex : Execution.Export IxVM_A.F} {key : Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hk : formalKeyOfCert cert ex = .ok key) (hsys : key.toPinnedSystem = some sys)
    (hc : key.preprocessedCommit.isSome = true) :
    ∃ fixedMaps, fixedMapsOf (certBytecode cert ex) = .ok fixedMaps ∧
      key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys
          (FixedTables.fixedTrace sys
            (fixedSourceOf ZMod.val (certBytecode cert ex)).fixedTables)] ∧
      FixedTableSem sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecode cert ex)).fixedTables)
        (Depth.system cert.cfg cert.prepared.system) (callableIndexOf (certBytecode cert ex))
        (lowerPlanFunctionsOrdered (callableIndexOf (certBytecode cert ex)) cert.plan).length
        (lowerFixedTables (F := Fp) fixedMaps 2) := by
  obtain ⟨fixedMaps, hfm, hcom, hsem⟩ := formalKeyOfCert_fixedTableSem hk hsys
  refine ⟨fixedMaps, hfm, ?_, hsem⟩
  rcases hcom with hcom | ⟨hnone, -⟩
  · exact hcom
  · rw [hnone] at hc; cases hc

end Ix.Cert.MultiStark.FormalKey

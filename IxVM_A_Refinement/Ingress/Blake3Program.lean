import IxVM_A_Refinement.Ingress.Blake3Elab

/-! # Standalone 32-byte `Blake3` + `Bytes` reference program (`Blake3Program`)

Emits `IxVM_A_Refinement.Blake3World.program` and `IxVM_A_Refinement.Blake3World.source`
sharing `IxVM_A.coreTables` (`IxVM_A.tablesChecked`). -/

set_option maxRecDepth 100000

#blake3_program

namespace IxVM_A_Refinement.Blake3World

open Aiur

/-- Standalone 32-byte BLAKE3 + `Bytes` library source sharing `IxVM_A.coreTables`. -/
def source : Generic.Source IxVM_A.F :=
  ⟨program, IxVM_A.coreTables, IxVM_A.tablesChecked⟩

end IxVM_A_Refinement.Blake3World

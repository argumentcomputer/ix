import Aiur.Modules.Emit
import Aiur.Library.Blake3.Goldilocks
import Aiur.Generic.Derive.Elab
import IxVM_A.Field
import IxVM_A.Tables
import IxVM_A.Static
import IxVM_A.ObsNames

/-! # Standalone 32-byte `Blake3` + `Bytes` library elaborator (`Blake3Elab`)

Elaborates `Aiur.Library.Blake3.Goldilocks.program` (`UInt8`, `UInt32`, `UInt64`,
`Lists`, `Fields`, 32-byte `Bytes`, `Blake3`) together with `IxVM_A.coreTables` into an
isolated reference world (`IxVM_A_Refinement.Blake3World.source`), decoupled from
`IxVM_A.source` (which runs native 64-byte `B2M16`).

Kept strictly inside `IxVM_A_Refinement` so legacy v6 `MultiStark` / `IxCCAiur`
world-transfer proofs continue to transfer `Blake3::*` and 32-byte `Bytes::address_eq`
without requiring `IxVM_A` itself to retain any 32-byte BLAKE3 circuit code. -/

namespace IxVM_A_Refinement.Blake3World.Elab
open Lean Elab Command
open Aiur

def functionName (symbol : String) : Name :=
  (symbol.splitOn "::").foldl Name.str `IxVM_A_Refinement.Blake3World

/-- Non-generic root symbols in `Aiur.Library.Blake3.Goldilocks.program` needed by the
standalone 32-byte `Blake3` + `Bytes` reference world. -/
def blake3Roots : List String :=
  [ "Blake3::hash"
  , "Blake3::pack_digest"
  , "Blake3::bytes_to_addr"
  , "Blake3::verify_bytes_against"
  , "Bytes::address_eq"
  , "UInt8::xor_check_right"
  , "UInt8::xor_split4_check_right"
  , "UInt8::xor_split7_check_right"
  , "UInt8::join4"
  , "UInt8::join7"
  , "UInt8::from_fields"
  , "UInt8::to_field"
  , "UInt8::xor"
  , "UInt8::xor_split4"
  , "UInt8::xor_split7"
  , "UInt32::less_than_fields"
  , "UInt32::from_field"
  , "UInt32::from_fields"
  , "UInt32::compact"
  , "UInt32::compact_field"
  , "UInt32::from_bytes"
  , "UInt32::to_bytes"
  , "UInt32::add"
  , "UInt32::add3"
  , "UInt32::xor"
  , "UInt32::rotr8"
  , "UInt32::rotr16"
  , "UInt32::xor_rotr7"
  , "UInt32::xor_rotr12"
  , "UInt32::add3_xor_rotr16"
  , "UInt32::add3_xor_rotr8"
  , "UInt32::add_xor_rotr12"
  , "UInt32::add_xor_rotr7"
  , "UInt64::is_zero"
  , "UInt64::wrapping_succ"
  , "Fields::is_zero"
  ]

elab "#blake3_program" : command => Modules.Frontend.uncounted do
  let input := Library.Blake3.Goldilocks.program
  let (world, _) ← ofExcept (Modules.collect input blake3Roots)
  let assembly ← ofExcept (Modules.assemble input world)
  let headers := { assembly.program with
    tables := assembly.program.tables.map fun t => { t with rows := [] } }
  let source ← ofExcept (Generic.prepare headers)
  let quoteField ← liftTermElabM (Modules.numeralQuoter (mkConst ``IxVM_A.F) (fun x : IxVM_A.F => x.val))
  letI := quoteField
  Modules.emitProgram (mkConst ``IxVM_A.F) `IxVM_A_Refinement.Blake3World functionName
    source.program (mkConst `IxVM_A.genericTables)

@[instance_reducible]
def target : Generic.Derive.Target IxVM_A.F where
  toNat x := x.val
  fieldNamespace := "IxVM_A"
  program := "IxVM_A_Refinement.Blake3World"
  source := "IxVM_A_Refinement.Blake3World.source"
  functionName symbol :=
    ((functionName symbol).replacePrefix `IxVM_A_Refinement.Blake3World .anonymous).toString
  mirrors := "IxVM.Refinement.Blake3Mirrors"
  obs := "IxVM.Refinement.Blake3Obs"
  obsNames := some IxVM_A.Derive.obsNames

end IxVM_A_Refinement.Blake3World.Elab

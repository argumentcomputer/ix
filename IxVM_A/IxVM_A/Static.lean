import IxVM_A.Program
import Aiur.Generic.StaticTableFacts
import Aiur.Library.U8.StaticTables

/-! # The prepared source's static tables

Backwards-compatible re-exports of the neutral Goldilocks `UInt8` static table definitions
and kernel-checked `typecheck` proof from `Aiur.Library.U8.StaticTables`.

`coreTables` retains its concrete definition over `IxVM_A.maps` (definitionally equal to
`Aiur.Library.U8.StaticTables.coreTables`) so all downstream `IxVM` / `IxVMRefinement`
proofs and audit guards stay 100% compatible without duplication. -/

set_option maxRecDepth 10000

namespace IxVM_A
open Aiur.Generic

export Aiur.Library.U8.StaticTables (
  coreLeaf coreRow pairInputs sumPairs u8Tables_eq
  byteInputsTable byteValuesTable byteBitsTable pairInputsTTable pairUnitsTable
  pairXorsTable pairAddsTable pairSubsTable pairMulsTable pairXorParts4Table
  pairXorParts7Table sumInputsTable sumBytesTable coreTableList
  FieldsOnly checkNames_fieldsOnly natCast_inj
  byteInputs_nodup sumInputs_nodup pairInputs_nodup
)

/-- The prepared source's static table program. -/
def coreTables : Aiur.Program F where
  functions := []
  tables := coreTableList
  maps := maps.map fun m =>
    { name := m.name, params := m.params.map fun (n, t) => (n, t.toCore),
      result := m.result.toCore, input := m.input, output := m.output }

theorem maps_eq_static : maps = Aiur.Library.U8.StaticTables.maps := rfl

theorem coreTables_eq_static : coreTables = Aiur.Library.U8.StaticTables.coreTables := rfl

/-- **The tables are the generator's**, made constants. -/
theorem coreTables_generator : coreTables.tables =
    (Aiur.Library.U8.tables.zip tableRowTypes).map fun (t, rowType) =>
      { name := "UInt8::" ++ t.name, rowType := rowType.toCore, rows := t.rows.map coreRow } :=
  Aiur.Library.U8.StaticTables.coreTables_generator

theorem table_ok (table : Aiur.Table F) (fields : FieldsOnly table.rowType)
    (free : table.rowType.pointerFree [] = true)
    (rows : ∀ row ∈ table.rows, row.type = table.rowType ∧ row.wellFormed [] = true) :
    Aiur.checkTable coreTables table = .ok () :=
  Aiur.Library.U8.StaticTables.table_ok table fields free rows

theorem tables_ok : ∀ table ∈ coreTables.tables, Aiur.checkTable coreTables table = .ok () :=
  Aiur.Library.U8.StaticTables.tables_ok

theorem find_byteInputs : coreTables.findTable? "UInt8::byte_inputs" = some byteInputsTable :=
  Aiur.Library.U8.StaticTables.find_byteInputs

theorem find_byteValues : coreTables.findTable? "UInt8::byte_values" = some byteValuesTable :=
  Aiur.Library.U8.StaticTables.find_byteValues

theorem find_byteBits : coreTables.findTable? "UInt8::byte_bits" = some byteBitsTable :=
  Aiur.Library.U8.StaticTables.find_byteBits

theorem find_pairInputsT : coreTables.findTable? "UInt8::pair_inputs" = some pairInputsTTable :=
  Aiur.Library.U8.StaticTables.find_pairInputsT

theorem find_pairUnits : coreTables.findTable? "UInt8::pair_units" = some pairUnitsTable :=
  Aiur.Library.U8.StaticTables.find_pairUnits

theorem find_pairXors : coreTables.findTable? "UInt8::pair_xors" = some pairXorsTable :=
  Aiur.Library.U8.StaticTables.find_pairXors

theorem find_pairAdds : coreTables.findTable? "UInt8::pair_adds" = some pairAddsTable :=
  Aiur.Library.U8.StaticTables.find_pairAdds

theorem find_pairSubs : coreTables.findTable? "UInt8::pair_subs" = some pairSubsTable :=
  Aiur.Library.U8.StaticTables.find_pairSubs

theorem find_pairMuls : coreTables.findTable? "UInt8::pair_muls" = some pairMulsTable :=
  Aiur.Library.U8.StaticTables.find_pairMuls

theorem find_pairXorParts4 : coreTables.findTable? "UInt8::pair_xor_parts4" = some pairXorParts4Table :=
  Aiur.Library.U8.StaticTables.find_pairXorParts4

theorem find_pairXorParts7 : coreTables.findTable? "UInt8::pair_xor_parts7" = some pairXorParts7Table :=
  Aiur.Library.U8.StaticTables.find_pairXorParts7

theorem find_sumInputs : coreTables.findTable? "UInt8::sum_inputs" = some sumInputsTable :=
  Aiur.Library.U8.StaticTables.find_sumInputs

theorem find_sumBytes : coreTables.findTable? "UInt8::sum_bytes" = some sumBytesTable :=
  Aiur.Library.U8.StaticTables.find_sumBytes

theorem maps_ok : ∀ map ∈ coreTables.maps, Aiur.checkMap coreTables map = .ok () :=
  Aiur.Library.U8.StaticTables.maps_ok

/-- **The static tables typecheck**, the obligation `Generic.Source` carries. -/
theorem tablesChecked : Aiur.typecheck coreTables = .ok () :=
  Aiur.Library.U8.StaticTables.tablesChecked

end IxVM_A

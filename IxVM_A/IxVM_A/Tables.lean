import IxVM_A.Field
import Aiur.Library.U8
import Aiur.Library.U8.StaticTables

/-! The checked IxVM (`IxVM-A`) program's tables, re-exported from the neutral byte-table
module (`Aiur.Library.U8.StaticTables`). The test suite `ixvm-source` checks that they are
the native preparation's. -/

namespace IxVM_A
open Aiur.Generic

/-- The elaborated row types of the byte tables, in the generator's order:
`UInt8::U8` is the opaque alias of `Field`, and `Parts4`, `Parts7` of
`(Field, Field)`. -/
abbrev tableRowTypes : List Ty := Aiur.Library.U8.StaticTables.tableRowTypes

/-- The prepared program's tables. -/
abbrev genericTables : List (Aiur.Generic.Table F) := Aiur.Library.U8.StaticTables.genericTables

end IxVM_A

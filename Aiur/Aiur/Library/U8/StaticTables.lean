import Aiur.Library.U8
import Aiur.Library.U32.Goldilocks
import Aiur.Generic.StaticTableFacts
import Aiur.Tables
import Aiur.Constant
import Aiur.Generic.Refinement.Mirror
import Batteries.Tactic.OpenPrivate

/-! # Goldilocks `UInt8` static tables and kernel-checked `typecheck` proof

Neutral definition of the `UInt8` byte tables (`genericTables`), their elaborated maps
(`maps`), the core static table program (`coreTables`), its kernel-checked typecheck proof
(`tablesChecked`), and map-call inversion (`rawSub_mapCall_inv`) over the Goldilocks field
`Aiur.Library.U32.Goldilocks.F`.

Shared by `IxVM` (`IxVM-A`), `MultiStarkSource`, and `IxCCAiur/IxCCAiur/Compression/Refine/` so
neutral programs and refinement modules do not need to depend on the `IxVM` package. -/

open private literal pair byteTy from Aiur.Library.U8

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Aiur.Library.U8.StaticTables
open Aiur.Generic

abbrev modulus := Aiur.Library.U32.Goldilocks.modulus
abbrev F := Aiur.Library.U32.Goldilocks.F

/-- The elaborated row types of the byte tables, in the generator's order:
`UInt8::U8` is the opaque alias of `Field`, and `Parts4`, `Parts7` of
`(Field, Field)`. -/
def tableRowTypes : List Generic.Ty :=
  [.tuple [.field], .field, .array .field 8, .tuple [.field, .field], .tuple [], .field,
    .tuple [.field, .field], .tuple [.field, .field], .tuple [.field, .field],
    .tuple [.field, .field], .tuple [.field, .field], .tuple [.field], .field]

/-- The prepared program's `UInt8` tables over `F`. -/
def genericTables : List (Aiur.Generic.Table F) :=
  (Aiur.Library.U8.tables.zip tableRowTypes).map fun (t, rowType) =>
    { name := "UInt8::" ++ t.name, rowType, rows := t.rows.map (Aiur.Generic.Expr.map Nat.cast) }

/-- The elaborated `UInt8` map declarations, matching `Aiur.Library.U8.declarations`
after module rewriting and alias expansion. -/
def maps : List Aiur.Generic.MapDecl := [
  { name := "UInt8::from_field", params := [("x", .field)], result := .field,
    input := "UInt8::byte_inputs", output := "UInt8::byte_values" },
  { name := "UInt8::raw_bit_decomposition", params := [("x", .field)], result := .array .field 8,
    input := "UInt8::byte_inputs", output := "UInt8::byte_bits" },
  { name := "UInt8::range_pair", params := [("a", .field), ("b", .field)], result := .tuple [],
    input := "UInt8::pair_inputs", output := "UInt8::pair_units" },
  { name := "UInt8::raw_xor", params := [("a", .field), ("b", .field)], result := .field,
    input := "UInt8::pair_inputs", output := "UInt8::pair_xors" },
  { name := "UInt8::raw_add", params := [("a", .field), ("b", .field)],
    result := .tuple [.field, .field],
    input := "UInt8::pair_inputs", output := "UInt8::pair_adds" },
  { name := "UInt8::raw_sub", params := [("a", .field), ("b", .field)],
    result := .tuple [.field, .field],
    input := "UInt8::pair_inputs", output := "UInt8::pair_subs" },
  { name := "UInt8::raw_mul", params := [("a", .field), ("b", .field)],
    result := .tuple [.field, .field],
    input := "UInt8::pair_inputs", output := "UInt8::pair_muls" },
  { name := "UInt8::raw_xor_split4", params := [("a", .field), ("b", .field)],
    result := .tuple [.field, .field],
    input := "UInt8::pair_inputs", output := "UInt8::pair_xor_parts4" },
  { name := "UInt8::raw_xor_split7", params := [("a", .field), ("b", .field)],
    result := .tuple [.field, .field],
    input := "UInt8::pair_inputs", output := "UInt8::pair_xor_parts7" },
  { name := "UInt8::raw_sum_byte", params := [("sum", .field)], result := .field,
    input := "UInt8::sum_inputs", output := "UInt8::sum_bytes" }
]

/-- A generated table cell over `F`, as a constant. -/
def coreLeaf : Generic.Expr Nat → Aiur.Constant F
  | .literal x => .field (x : F)
  | _ => .tuple []

/-- A generated table row over `F`, as static preparation makes it a constant. -/
def coreRow : Generic.Expr Nat → Aiur.Constant F
  | .literal x => .field (x : F)
  | .tuple xs => .tuple (xs.map coreLeaf)
  | .array xs => .tuple (xs.map coreLeaf)
  | _ => .tuple []

/-- The byte pairs the pair tables range over. -/
def pairInputs : List (Nat × Nat) :=
  (List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)

/-- The sums the carry tables range over, with their low bytes. -/
def sumPairs : List (Nat × Nat) := Aiur.Library.Carry.rows 256 768

/-- `Aiur.Library.U8.tables`, its `let`s unfolded. -/
theorem u8Tables_eq : Aiur.Library.U8.tables = [
    ⟨"byte_inputs", .tuple [.field], (List.range 256).map fun x => .tuple [.literal x]⟩,
    ⟨"byte_values", .named "U8" [], (List.range 256).map fun x => .literal x⟩,
    ⟨"byte_bits", .array .field 8, (List.range 256).map fun x =>
      .array ((List.range 8).map fun i => .literal ((x / 2^i) % 2))⟩,
    ⟨"pair_inputs", .tuple [.field, .field], pairInputs.map fun (a,b) =>
      .tuple [.literal a, .literal b]⟩,
    ⟨"pair_units", .tuple [], pairInputs.map fun _ => .tuple []⟩,
    ⟨"pair_xors", .named "U8" [], pairInputs.map fun (a,b) => .literal (Nat.xor a b)⟩,
    ⟨"pair_adds", .tuple [.named "U8" [], .named "U8" []], pairInputs.map fun (a,b) =>
      .tuple [.literal ((a+b)%256), .literal ((a+b)/256)]⟩,
    ⟨"pair_subs", .tuple [.named "U8" [], .named "U8" []], pairInputs.map fun (a,b) =>
      .tuple [.literal ((a+256-b)%256), .literal (if a < b then 1 else 0)]⟩,
    ⟨"pair_muls", .tuple [.named "U8" [], .named "U8" []], pairInputs.map fun (a,b) =>
      .tuple [.literal ((a*b)%256), .literal ((a*b)/256)]⟩,
    ⟨"pair_xor_parts4", .named "Parts4" [], pairInputs.map fun (a,b) =>
      .tuple [.literal (Nat.xor a b / 16), .literal ((Nat.xor a b % 16) * 16)]⟩,
    ⟨"pair_xor_parts7", .named "Parts7" [], pairInputs.map fun (a,b) =>
      .tuple [.literal (Nat.xor a b / 128), .literal ((Nat.xor a b % 128) * 2)]⟩,
    ⟨"sum_inputs", .tuple [.field], sumPairs.map fun (n, _) => .tuple [.literal n]⟩,
    ⟨"sum_bytes", .named "U8" [], sumPairs.map fun (_, b) => .literal b⟩] := rfl

/-! ## The tables -/

def byteInputsTable : Aiur.Table F where
  name := "UInt8::" ++ "byte_inputs"
  rowType := (Generic.Ty.tuple [.field]).toCore
  rows := ((List.range 256).map fun x => .tuple [.literal x]).map coreRow

def byteValuesTable : Aiur.Table F where
  name := "UInt8::" ++ "byte_values"
  rowType := Generic.Ty.field.toCore
  rows := ((List.range 256).map fun x => .literal x).map coreRow

def byteBitsTable : Aiur.Table F where
  name := "UInt8::" ++ "byte_bits"
  rowType := (Generic.Ty.array .field 8).toCore
  rows := ((List.range 256).map fun x => Generic.Expr.array ((List.range 8).map fun i => .literal ((x / 2^i) % 2))).map coreRow

def pairInputsTTable : Aiur.Table F where
  name := "UInt8::" ++ "pair_inputs"
  rowType := (Generic.Ty.tuple [.field, .field]).toCore
  rows := (pairInputs.map fun (a,b) => .tuple [.literal a, .literal b]).map coreRow

def pairUnitsTable : Aiur.Table F where
  name := "UInt8::" ++ "pair_units"
  rowType := (Generic.Ty.tuple []).toCore
  rows := (pairInputs.map fun _ => .tuple []).map coreRow

def pairXorsTable : Aiur.Table F where
  name := "UInt8::" ++ "pair_xors"
  rowType := Generic.Ty.field.toCore
  rows := (pairInputs.map fun (a,b) => .literal (Nat.xor a b)).map coreRow

def pairAddsTable : Aiur.Table F where
  name := "UInt8::" ++ "pair_adds"
  rowType := (Generic.Ty.tuple [.field, .field]).toCore
  rows := (pairInputs.map fun (a,b) => .tuple [.literal ((a+b)%256), .literal ((a+b)/256)]).map coreRow

def pairSubsTable : Aiur.Table F where
  name := "UInt8::" ++ "pair_subs"
  rowType := (Generic.Ty.tuple [.field, .field]).toCore
  rows := (pairInputs.map fun (a,b) => .tuple [.literal ((a+256-b)%256), .literal (if a < b then 1 else 0)]).map coreRow

def pairMulsTable : Aiur.Table F where
  name := "UInt8::" ++ "pair_muls"
  rowType := (Generic.Ty.tuple [.field, .field]).toCore
  rows := (pairInputs.map fun (a,b) => .tuple [.literal ((a*b)%256), .literal ((a*b)/256)]).map coreRow

def pairXorParts4Table : Aiur.Table F where
  name := "UInt8::" ++ "pair_xor_parts4"
  rowType := (Generic.Ty.tuple [.field, .field]).toCore
  rows := (pairInputs.map fun (a,b) => .tuple [.literal (Nat.xor a b / 16), .literal ((Nat.xor a b % 16) * 16)]).map coreRow

def pairXorParts7Table : Aiur.Table F where
  name := "UInt8::" ++ "pair_xor_parts7"
  rowType := (Generic.Ty.tuple [.field, .field]).toCore
  rows := (pairInputs.map fun (a,b) => .tuple [.literal (Nat.xor a b / 128), .literal ((Nat.xor a b % 128) * 2)]).map coreRow

def sumInputsTable : Aiur.Table F where
  name := "UInt8::" ++ "sum_inputs"
  rowType := (Generic.Ty.tuple [.field]).toCore
  rows := (sumPairs.map fun (n, _) => .tuple [.literal n]).map coreRow

def sumBytesTable : Aiur.Table F where
  name := "UInt8::" ++ "sum_bytes"
  rowType := Generic.Ty.field.toCore
  rows := (sumPairs.map fun (_, b) => .literal b).map coreRow

def coreTableList : List (Aiur.Table F) :=
  [byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable,
    pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table,
    pairXorParts7Table, sumInputsTable, sumBytesTable]

/-- The prepared source's static table program. -/
def coreTables : Aiur.Program F where
  functions := []
  tables := coreTableList
  maps := maps.map fun m =>
    { name := m.name, params := m.params.map fun (n, t) => (n, t.toCore),
      result := m.result.toCore, input := m.input, output := m.output }

/-- **The tables are the generator's**, made constants. -/
theorem coreTables_generator : coreTables.tables =
    (Aiur.Library.U8.tables.zip tableRowTypes).map fun (t, rowType) =>
      { name := "UInt8::" ++ t.name, rowType := rowType.toCore, rows := t.rows.map coreRow } := by
  rw [u8Tables_eq]
  rfl

/-! ## Rows -/

/-- A row type made of fields only, as every byte table's is. -/
def FieldsOnly : Aiur.Ty → Prop
  | .field => True
  | .tuple ts => ∀ t ∈ ts, t = .field
  | _ => False

theorem checkNames_fieldsOnly (decls : Aiur.Declarations) :
    ∀ t : Aiur.Ty, FieldsOnly t → t.checkNames decls = .ok ()
  | .field, _ => by simp [Aiur.Ty.checkNames]
  | .tuple ts, h => by
    unfold Aiur.Ty.checkNames
    exact Aiur.forIn_ok_of fun t ht => by rw [h t ht]; simp [Aiur.Ty.checkNames]
  | .ptr _, h | .enum _, h => h.elim

theorem table_ok (table : Aiur.Table F) (fields : FieldsOnly table.rowType)
    (free : table.rowType.pointerFree [] = true)
    (rows : ∀ row ∈ table.rows, row.type = table.rowType ∧ row.wellFormed [] = true) :
    Aiur.checkTable coreTables table = .ok () :=
  Aiur.checkTable_ok_of (checkNames_fieldsOnly _ _ fields) free rows

theorem tables_ok : ∀ table ∈ coreTables.tables, Aiur.checkTable coreTables table = .ok () := by
  intro table member
  simp only [coreTables, coreTableList, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply table_ok
    · simp [FieldsOnly, Generic.Ty.toCore, byteInputsTable, byteValuesTable, byteBitsTable,
        pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable,
        pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]
    · decide +kernel
    · intro row member
      simp only [byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable,
        pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable,
        pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable,
        List.map_map, List.mem_map, Function.comp] at member ⊢
      obtain ⟨x, -, rfl⟩ := member
      simp [coreRow, coreLeaf, Aiur.Value.type, Aiur.Value.wellFormed, Generic.Ty.toCore, List.map_map,
        Function.comp_def]

/-! ## Distinct inputs -/

theorem natCast_inj {a b : Nat} (ha : a < 1024) (hb : b < 1024) (h : (a : F) = (b : F)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have hm : (1024 : Nat) ≤ Aiur.Library.U32.Goldilocks.modulus := by
    simp only [Aiur.Library.U32.Goldilocks.modulus]; omega
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

theorem byteInputs_nodup : byteInputsTable.rows.Nodup := by
  simp only [byteInputsTable, List.map_map]
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy h
  simp only [List.mem_range] at hx hy
  simp only [Function.comp, coreRow, coreLeaf, List.map, Aiur.Value.tuple.injEq,
    List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
  exact natCast_inj (by omega) (by omega) h

theorem sumInputs_nodup : sumInputsTable.rows.Nodup := by
  simp only [sumInputsTable, sumPairs, Aiur.Library.Carry.rows, List.map_map]
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy h
  simp only [List.mem_range] at hx hy
  simp only [Function.comp, coreRow, coreLeaf, List.map, Aiur.Value.tuple.injEq,
    List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
  exact natCast_inj (by omega) (by omega) h

theorem pairInputs_nodup : pairInputsTTable.rows.Nodup := by
  simp only [pairInputsTTable, List.map_map]
  apply List.Nodup.map_on
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    simp only [pairInputs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hp hq
    obtain ⟨a', ha, b', hb, rfl, rfl⟩ := hp
    obtain ⟨c', hc, d', hd, rfl, rfl⟩ := hq
    simp only [Function.comp, coreRow, coreLeaf, List.map, Aiur.Value.tuple.injEq,
      List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
    rw [natCast_inj (by omega) (by omega) h.1, natCast_inj (by omega) (by omega) h.2]
  · unfold pairInputs
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => List.nodup_range.map_on (fun x _ y _ h => by simpa using h), ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
    exact hab (Prod.mk.inj h).1.symm

/-! ## Maps -/

theorem find_byteInputs : coreTables.findTable? "UInt8::byte_inputs" = some byteInputsTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_byteValues : coreTables.findTable? "UInt8::byte_values" = some byteValuesTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_byteBits : coreTables.findTable? "UInt8::byte_bits" = some byteBitsTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_pairInputsT : coreTables.findTable? "UInt8::pair_inputs" = some pairInputsTTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_pairUnits : coreTables.findTable? "UInt8::pair_units" = some pairUnitsTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_pairXors : coreTables.findTable? "UInt8::pair_xors" = some pairXorsTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_pairAdds : coreTables.findTable? "UInt8::pair_adds" = some pairAddsTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_pairSubs : coreTables.findTable? "UInt8::pair_subs" = some pairSubsTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_pairMuls : coreTables.findTable? "UInt8::pair_muls" = some pairMulsTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_pairXorParts4 : coreTables.findTable? "UInt8::pair_xor_parts4" = some pairXorParts4Table := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_pairXorParts7 : coreTables.findTable? "UInt8::pair_xor_parts7" = some pairXorParts7Table := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_sumInputs : coreTables.findTable? "UInt8::sum_inputs" = some sumInputsTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem find_sumBytes : coreTables.findTable? "UInt8::sum_bytes" = some sumBytesTable := by
  simp [coreTables, coreTableList, Aiur.Program.findTable?, byteInputsTable, byteValuesTable, byteBitsTable, pairInputsTTable, pairUnitsTable, pairXorsTable, pairAddsTable, pairSubsTable, pairMulsTable, pairXorParts4Table, pairXorParts7Table, sumInputsTable, sumBytesTable]

theorem maps_ok : ∀ map ∈ coreTables.maps, Aiur.checkMap coreTables map = .ok () := by
  intro map member
  simp only [coreTables, maps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_byteInputs find_byteValues (by decide +kernel)
      (by decide +kernel) (by simp [byteInputsTable, byteValuesTable]) byteInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_byteInputs find_byteBits (by decide +kernel)
      (by decide +kernel) (by simp [byteInputsTable, byteBitsTable]) byteInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_pairInputsT find_pairUnits (by decide +kernel)
      (by decide +kernel) (by simp [pairInputsTTable, pairUnitsTable]) pairInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_pairInputsT find_pairXors (by decide +kernel)
      (by decide +kernel) (by simp [pairInputsTTable, pairXorsTable]) pairInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_pairInputsT find_pairAdds (by decide +kernel)
      (by decide +kernel) (by simp [pairInputsTTable, pairAddsTable]) pairInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_pairInputsT find_pairSubs (by decide +kernel)
      (by decide +kernel) (by simp [pairInputsTTable, pairSubsTable]) pairInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_pairInputsT find_pairMuls (by decide +kernel)
      (by decide +kernel) (by simp [pairInputsTTable, pairMulsTable]) pairInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_pairInputsT find_pairXorParts4
      (by decide +kernel) (by decide +kernel) (by simp [pairInputsTTable, pairXorParts4Table])
      pairInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_pairInputsT find_pairXorParts7
      (by decide +kernel) (by decide +kernel) (by simp [pairInputsTTable, pairXorParts7Table])
      pairInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_sumInputs find_sumBytes (by decide +kernel)
      (by decide +kernel) (by simp [sumInputsTable, sumBytesTable]) sumInputs_nodup

/-- **The static tables typecheck**, the obligation `Generic.Source` carries. -/
theorem tablesChecked : Aiur.typecheck coreTables = .ok () :=
  Aiur.typecheck_ok_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tables_ok maps_ok

/-! ## Map-call inversion helpers -/

section MapCallInv
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

theorem mem_zip_map {α β γ : Type} {l : List α} {f : α → β} {g : α → γ} {x : α} (hx : x ∈ l) :
    (f x, g x) ∈ (l.map f).zip (l.map g) := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact .inl rfl
    · exact .inr (ih hx)

theorem mem_zip_map_iff {α β γ : Type} {l : List α} {f : α → β} {g : α → γ} {p : β × γ} :
    p ∈ (l.map f).zip (l.map g) ↔ ∃ x ∈ l, p = (f x, g x) := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨a, .inl rfl, rfl⟩
      · exact ⟨x, .inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨x, hx, rfl⟩

/-- The static map `UInt8::raw_sub`. -/
def rawSubMap : Aiur.MapDecl := coreTables.maps[5]'(by decide)

theorem find_rawSubMap :
    coreTables.findMap? "UInt8::raw_sub" = some rawSubMap := by
  decide +kernel

/-- **Any successful `UInt8::raw_sub` map call** is on two bytes `a`, `b`, returns
`((a - b) mod 256, [a < b])`, and leaves the heap unchanged. -/
theorem rawSub_mapCall_inv {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall coreTables "UInt8::raw_sub" [v1, v2] h = some (w, h')) :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      w = .tuple [.field (((a + 256 - b) % 256 : Nat) : F),
        .field ((if a < b then 1 else 0 : Nat) : F)] := by
  unfold mapCall at hm
  cases looked : lookupMap coreTables "UInt8::raw_sub" [v1, v2] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change coreTables.findMap? "UInt8::raw_sub" = some map at found
    rw [find_rawSubMap, Option.some.injEq] at found
    subst found
    have rows : coreTables.mapRows rawSubMap =
        pairInputsTTable.rows.zip pairSubsTable.rows := by
      simp only [Aiur.Program.mapRows,
        show rawSubMap.input = "UInt8::pair_inputs" from rfl,
        show rawSubMap.output = "UInt8::pair_subs" from rfl,
        find_pairInputsT, find_pairSubs]
    change (key, row) ∈ coreTables.mapRows rawSubMap at mem
    rw [rows] at mem
    simp only [pairInputsTTable, pairSubsTable, List.map_map] at mem
    obtain ⟨p, hp, hkr⟩ := mem_zip_map_iff.mp mem
    rcases p with ⟨a, b⟩
    simp only [pairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
    simp only [Function.comp, coreRow, coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    rcases hv with ⟨rfl, rfl⟩
    refine ⟨rfl, a, b, ha, hb, rfl, rfl, ?_⟩
    simp [Constant.toValue, Value.mapAddress]

end MapCallInv

end Aiur.Library.U8.StaticTables

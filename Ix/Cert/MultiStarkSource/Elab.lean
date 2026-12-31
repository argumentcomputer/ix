import Aiur.Modules.Emit
import Aiur.Modules.Frontend
import MultiStark.Program
import Aiur.Library.U8.StaticTables

set_option autoImplicit false

/-! # The MultiStark programs as named Lean constants

`#multistark_program aggregate` and `#multistark_program recursion` prepare
`MultiStark.aggregateProgram` (entry `MultiStark::ix_aggr`) and
`MultiStark.recursionProgram` (entry `MultiStark::verify_multi_stark_proof`) as
`Aiur.Modules.prepare` does (collect, assemble, `Generic.prepare`) and emit the prepared
program's functions as constants (`Aiur.Modules.emitProgram`'s layout), so that execution,
the derived helpers and hand proofs share one definition of each function.

* The aggregator's functions are `MultiStarkSource.Aggregate.<Module>.<fn>`, its program
  `MultiStarkSource.Aggregate.program`.
* The recursive verifier's functions are `MultiStarkSource.Recursion.<Module>.<fn>`. A
  function the aggregator has with the same prepared definition is emitted as a
  constant whose value is the aggregator's constant, so the two programs share their
  bodies.

The static tables are those of the byte-table generator
(`Aiur.Library.U8.StaticTables.genericTables`): both
programs' only tables are the `UInt8` byte tables, and the command checks that the prepared
program's tables are the generator's, row by row as static preparation reads them.
Their rows are not quoted. -/

namespace MultiStarkSource.Elab
open Lean Elab Command
open Aiur

/-- The field. -/
abbrev F := MultiStark.F

/-- The constant of the function `symbol` in the program namespace `ns`: the symbol's
`::`-separated parts under `ns`, the entry module `MultiStark` named `Entry` so that the
namespace `MultiStark` is not shadowed under `ns`. -/
def functionName (ns : Name) (symbol : String) : Name :=
  let parts := match symbol.splitOn "::" with
    | "MultiStark" :: rest => "Entry" :: rest
    | parts => parts
  parts.foldl Name.str ns

/-- Prepare `p` for its entry point as `Aiur.Modules.prepare` does, with the static
tables' rows left out of `Generic.prepare` (their row types are what it reads). Returns
the prepared source and the assembled tables with their rows. -/
def prepareProgram (p : Modules.Program F) (entry : String) :
    Except String (Generic.Source F × List (Generic.Table F)) := do
  Modules.checkTemplates p
  let (world, _) ← Modules.collect p [entry]
  Modules.checkWorld p world
  let assembly ← Modules.assemble p world
  let headers := { assembly.program with
    tables := assembly.program.tables.map fun t => { t with rows := [] } }
  let source ← Generic.prepare headers
  source.checkEntry entry
  return (source, assembly.program.tables)

private def emit (name : Name) (type value : Lean.Expr) : CommandElabM Unit := do
  liftCoreM <| addAndCompile (.defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe })
  liftCoreM <| enableRealizationsForConst name

/-- Emit the prepared program `program` under `ns`, its tables being
`Aiur.Library.U8.StaticTables.genericTables`. A function equal to one of `shared` (by name) is
emitted as that function's constant under `sharedNs`. -/
def emitPreparedWith (quoteField : ToExpr F) (ns : Name) (program : Generic.Program F)
    (shared : List (Generic.Function F)) (sharedNs : Name) : CommandElabM Unit :=
  letI := quoteField
  do
    let fieldType := mkConst ``MultiStark.F
    let functionType := mkApp (mkConst ``Generic.Function) fieldType
    let mut functions : Array Lean.Expr := #[]
    for func in program.functions do
      let name := functionName ns func.name
      let value := match shared.find? (·.name == func.name) with
        | some g => if g == func then mkConst (functionName sharedNs func.name) else toExpr func
        | none => toExpr func
      emit name functionType value
      functions := functions.push (mkConst name)
    let functionList := functions.foldr
      (fun f tail => mkApp3 (mkConst ``List.cons [0]) functionType f tail)
      (mkApp (mkConst ``List.nil [0]) functionType)
    let sections := [
      ("functions", mkApp (mkConst ``List [0]) functionType, functionList),
      ("enums", toTypeExpr (List Generic.EnumDecl), toExpr program.enums),
      ("structs", toTypeExpr (List Generic.StructDecl), toExpr program.structs),
      ("maps", toTypeExpr (List Generic.MapDecl), toExpr program.maps),
      ("aliases", toTypeExpr (List Generic.AliasDecl), toExpr program.aliases),
      ("consts", mkApp (mkConst ``List [0]) (mkApp (mkConst ``Generic.ConstDecl) fieldType),
        toExpr program.consts)]
    for (name, type, value) in sections do
      emit (ns.str name) type value
    let value := mkAppN (mkConst ``Generic.Program.mk) #[fieldType,
      mkConst (ns.str "functions"), mkConst (ns.str "enums"), mkConst (ns.str "structs"),
      mkConst ``Aiur.Library.U8.StaticTables.genericTables, mkConst (ns.str "maps"), mkConst (ns.str "aliases"),
      mkConst (ns.str "consts")]
    emit (ns.str "program") (mkApp (mkConst ``Generic.Program) fieldType) value

/-- `emitPreparedWith`, field elements quoted as numerals of `MultiStark.F`. -/
def emitPrepared (ns : Name) (program : Generic.Program F)
    (shared : List (Generic.Function F)) (sharedNs : Name) : CommandElabM Unit := do
  let quoteField ← liftTermElabM
    (Modules.numeralQuoter (mkConst ``MultiStark.F) (fun x : F => x.val))
  emitPreparedWith quoteField ns program shared sharedNs

/-- The prepared aggregator, and the tables its assembly carries. -/
def aggregate : Except String (Generic.Source F × List (Generic.Table F)) :=
  prepareProgram MultiStark.aggregateProgram "MultiStark::ix_aggr"

/-- The prepared recursive verifier, and the tables its assembly carries. -/
def recursion : Except String (Generic.Source F × List (Generic.Table F)) :=
  prepareProgram MultiStark.recursionProgram "MultiStark::verify_multi_stark_proof"

/-- A table's rows as static preparation makes them constants (`Generic.constantOfSource`). -/
def staticRows (t : Generic.Table F) : Option (List (Aiur.Constant F)) :=
  (t.rows.mapM Generic.constantOfSource).toOption

/-- The tables are the byte-table generator's: the prepared tables `prepared` have its names
and elaborated row types, and the assembled rows `assembled` are rows that static
preparation makes the same constants as the generator's. -/
def checkTables (prepared assembled : List (Generic.Table F)) : Except String Unit := do
  let gen := Aiur.Library.U8.StaticTables.genericTables
  unless prepared.length == gen.length && assembled.length == gen.length do
    throw s!"the prepared program has {prepared.length} tables, the generator {gen.length}"
  for ((p, a), g) in (prepared.zip assembled).zip gen do
    unless p.name == g.name && p.rowType == g.rowType do
      throw s!"the prepared program's table {p.name} is not the generator's {g.name}"
    unless staticRows a == staticRows g do
      let shown (r : Option (List (Aiur.Constant F))) := reprStr ((r.getD []).take 2)
      throw s!"the rows of {a.name} are not the generator's: {shown (staticRows a)} vs {shown (staticRows g)} ({a.rows.length} vs {g.rows.length} rows)"

/-- `#multistark_program aggregate` emits the prepared aggregator under
`MultiStarkSource.Aggregate`; `#multistark_program recursion` emits the prepared recursive
verifier under `MultiStarkSource.Recursion`, sharing the aggregator's equal functions. -/
syntax "#multistark_program " ident : command

elab_rules : command
  | `(#multistark_program $which:ident) => Modules.Frontend.uncounted do
    match which.getId with
    | `aggregate =>
      let (source, tables) ← ofExcept aggregate
      ofExcept (checkTables source.program.tables tables)
      emitPrepared `MultiStarkSource.Aggregate source.program [] .anonymous
    | `recursion =>
      let (source, tables) ← ofExcept recursion
      ofExcept (checkTables source.program.tables tables)
      let (aggr, _) ← ofExcept aggregate
      emitPrepared `MultiStarkSource.Recursion source.program aggr.program.functions
        `MultiStarkSource.Aggregate
    | other => throwError "no MultiStark program '{other}': expected aggregate or recursion"

end MultiStarkSource.Elab

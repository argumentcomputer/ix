import IxCCAiur.Lower
import IxCCAiur.Gadgets
import Aiur.Generic.SourceSemantics
import Aiur.Generic.Equality

/-! # The world hypothesis, checked

`Backward.LoweredWorld P prog world` says three things about the Aiur source
a lowered program is evaluated in: `prog` is `lowerProgram P`; the `UInt64`
library's contracts hold in `world`; and every function of `prog` is bound in
`world` under `Prog::<name>` with its qualified body. `Backward` and
`Compose` take it as a hypothesis.

Here it follows from a Boolean evaluated on the prepared source
(`checkWorld`, with `loweredWorld_of_check`):

* `checkTables`: the three `UInt8` maps are tables and not functions, each
  reads the two tables it should, and the five tables have the rows the
  contracts are proved from (`Gadgets.U8TablesMatch`);
* `Gadgets.checkU64Functions`: the seventeen `UInt8`/`UInt64` functions the
  contracts are proved about are in the source with exactly the bodies the
  proofs invert, and `UInt8::BYTE_0` is the literal `0`
  (`Gadgets.U64LibraryWorld`);
* `checkFunctions`: every lowered function is in the source under its
  qualified name, without type parameters, with the same parameter names and
  with the body `Lower.qualifyExprF` predicts.

The comparisons of bodies are `==` on `Aiur.Generic.Expr`, which is equality
(`Aiur/Aiur/Generic/LawfulBEq.lean`). The driver evaluates `checkWorld` on
what `Aiur.Modules.prepare` returns before it writes a package
(`IxCCAiur.Main`), so the hypothesis is a computed fact about each program
that is proved, not an assumption about the linker and the elaborator. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.World

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Gadgets

variable {F : Type} [Field F] [DecidableEq F]

/-! ## The `UInt8` tables -/

/-- `name` is not a function of the source (so a call of it is a table lookup). -/
def checkNoFunction (s : Generic.Source F) (name : String) : Bool :=
  (s.program.sourceFunction? name).isNone

/-- The static map `name` reads table `input` and answers from table `output`. -/
def checkMap (s : Generic.Source F) (name input output : String) : Bool :=
  match s.tables.findMap? name with
  | some m => decide (m.input = input) && decide (m.output = output)
  | none => false

/-- The static table `name` has exactly the rows `rows`. -/
def checkTable (s : Generic.Source F) (name : String) (rows : List (Constant F)) : Bool :=
  match s.tables.findTable? name with
  | some t => decide (t.rows = rows)
  | none => false

/-- The three `UInt8` maps and their five tables are the ones
`Gadgets.u8MapSpec_of_source` reads (`Gadgets.U8TablesMatch`). -/
def checkTables (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::range_pair" &&
  checkNoFunction s "UInt8::raw_xor" &&
  checkNoFunction s "UInt8::raw_sum_byte" &&
  checkMap s "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" &&
  checkMap s "UInt8::raw_xor" "UInt8::pair_inputs" "UInt8::pair_xors" &&
  checkMap s "UInt8::raw_sum_byte" "UInt8::sum_inputs" "UInt8::sum_bytes" &&
  checkTable s "UInt8::pair_inputs"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun (a, b) => .tuple [.field (a : F), .field (b : F)]) &&
  checkTable s "UInt8::pair_units"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun _ => .tuple []) &&
  checkTable s "UInt8::pair_xors"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun (a, b) => .field ((Nat.xor a b : Nat) : F)) &&
  checkTable s "UInt8::sum_inputs"
    ((Carry.rows 256 768).map fun (n, _) => .tuple [.field (n : F)]) &&
  checkTable s "UInt8::sum_bytes"
    ((Carry.rows 256 768).map fun (_, b) => .field (b : F))

/-! ## The lowered functions -/

/-- The lowered function `g` is in the source as `Prog::<name>`, without type
parameters, with `g`'s parameter names and its qualified body. -/
def checkFunction (s : Generic.Source F) (g : Fn) : Bool :=
  match s.program.findFunction? (qualified g.name) with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == g.params.map Prod.fst) &&
      (f.body == qualifyExprF F g.body)
  | none => false

/-- Every function of the lowered program passes `checkFunction`. -/
def checkFunctions (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : Bool :=
  prog.functions.all (checkFunction s)

/-- The lowered functions that fail `checkFunction` (for a report; empty
exactly when `checkFunctions` holds). -/
def failing (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : List String :=
  (prog.functions.filter fun g => !checkFunction s g).map (·.name)

/-- **The world check**: the tables, the library's functions and the lowered
functions. -/
def checkWorld (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : Bool :=
  checkTables s && checkU64Functions s && checkFunctions s prog

end IxCC.AiurBackend.World

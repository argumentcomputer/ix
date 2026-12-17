import IxCCAiur.GoldilocksLimbMul
import IxCCAiur.World
import IxCCAiur.Schedule
import Lean.Data.Json

/-! # Certified Fixed-`IxVM` Verifying-Key Table Linker (`IxCCAiur.FixedIxvmLink`)

Links a concrete Protocol `v6` `IxVM` verifying key into a compiled `IxCCAiur` aggregation
program without depending on `IxCCAiurCompression` or `MultiStark`:

1. **`FlatFixedTables` & JSON Loader**:
   Pure table representation (`meta`, `nodes`, `ids`, `lookups`, `circuits`, `tlimbs`, `prepCap`,
   `weights`, `romWidths`) with format `"ixcc-aiur/fixed-ixvm-tables/1"` and fail-closed
   well-formedness checks (`isWellFormed`, `validate`).
2. **`FixedIxvmKey` Aiur Module (`fixedIxvmModule`)**:
   Emits the 18 read-only tables (`<stem>_inputs`, `<stem>_values`), the 9 table maps
   (`FixedIxvmKey::key_{meta,node,id,lookup,circuit,tlimb,prep_cap,weight,rom_width}`), and 9
   `inline fn` wrappers (`FixedIxvmKey::get_*`) so `InlineFuse` signature extraction
   (`fnSigsOfSource`) resolves all 9 operations while `Aiur.Inlining` compiles each call to a
   single `Lookup` instruction.
3. **Adaptive `@[circuit_intrinsic "fixed_ixvm.*"]` Lowering**:
   Replaces the bodies of scheduled `fixed_ixvm.*` functions with 1-lookup bodies over
   `FixedIxvmKey::get_*`, adapting seamlessly to `BigNatLower` field vs. `Limbs` choices via
   `GlLimbPrim::decode_canonical_limb` + `assert_eq!` on limb indices (preventing modular wraparound)
   and `GoldilocksLimbMul.fastEncodeExpr` on limb outputs, and leaving every unbound function
   untouched (`lowerFixedIxvmFns_preserves_unbound`).
4. **Decidable World Check (`checkFixedIxvmWorld`)**:
   Verifies every map, input table, value table, and inline getter in the prepared
   `Aiur.Generic.Source` against `FlatFixedTables`.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.FixedIxvmLink

open Aiur Aiur.Generic
open IxCC.AiurBackend.Lower
  (Expr Pat Fn vE litE letE seqE matchE callE assertion funName isPlainExpr isPlainList isPlainArms)
open IxCC.AiurBackend.BigNatLower (limbsTy)

/-! ## Section 1: Pure `FlatFixedTables` Representation & JSON Loader -/

/-- Canonical format identifier for `--ixvm-tables` JSON files. -/
def flatFixedTablesFormat : String := "ixcc-aiur/fixed-ixvm-tables/1"

/-- Module name for the generated read-only verifying-key tables, maps, and inline getters. -/
def fixedIxvmModuleName : String := "FixedIxvmKey"

/-- Pure flattened verifying-key table data loaded from JSON (`--ixvm-tables`). -/
structure FlatFixedTables where
  metaVals : List Nat := []
  nodes : List (List Nat) := []
  ids : List Nat := []
  lookups : List (List Nat) := []
  circuits : List (List Nat) := []
  tlimbs : List (List Nat) := []
  prepCap : List (List Nat) := []
  weights : List Nat := []
  romWidths : List Nat := []
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Expected arity of each `StarkWire.SysNode` constructor (`0..9`). -/
def sysNodeCtorArity : Nat → Option Nat
  | 0 => some 1 -- const (val)
  | 1 => some 3 -- var (src, off, idx)
  | 2 => some 1 -- pub (idx)
  | 3 => some 0 -- isFirstRow
  | 4 => some 0 -- isLastRow
  | 5 => some 0 -- isTransition
  | 6 => some 2 -- add (a, b)
  | 7 => some 2 -- sub (a, b)
  | 8 => some 2 -- mul (a, b)
  | 9 => some 1 -- neg (a)
  | _ => none

/-- Decidable well-formedness predicate for `FlatFixedTables` over Goldilocks `p_GL`. -/
def FlatFixedTables.isWellFormed (t : FlatFixedTables) : Bool :=
  let p := FieldLower.goldilocksModulus
  let inField (n : Nat) : Bool := decide (n < p)
  let inByte (n : Nat) : Bool := decide (n < 256)
  let okRows (width : Nat) (elemOk : Nat → Bool) (rs : List (List Nat)) : Bool :=
    inField rs.length && rs.all fun r => r.length == width && r.all elemOk
  t.metaVals.length == 23 &&
  t.metaVals.all inField &&
  okRows 4 inField t.nodes &&
  t.nodes.all (fun r => decide (r.getD 0 10 < 10)) &&
  inField t.ids.length && t.ids.all inField &&
  okRows 3 inField t.lookups &&
  okRows 13 inField t.circuits &&
  t.tlimbs.length == 19 + 7 * t.circuits.length &&
  okRows 8 inByte t.tlimbs &&
  (t.prepCap.length == 0 || t.prepCap.length == 4) &&
  okRows 8 inByte t.prepCap &&
  t.weights.length == t.circuits.length &&
  t.weights.all inField &&
  inField t.romWidths.length && t.romWidths.all inField &&
  t.metaVals[16]? == some t.circuits.length &&
  t.metaVals[17]? == some t.tlimbs.length &&
  t.metaVals[18]? == some (if t.prepCap.length == 4 then 1 else 0) &&
  t.metaVals[21]? == some t.romWidths.length &&
  t.metaVals[22]? == some t.lookups.length

/-- Fail-closed validation of `FlatFixedTables` with specific diagnostics. -/
def FlatFixedTables.validate (t : FlatFixedTables) : Except String Unit := do
  let p := FieldLower.goldilocksModulus
  unless t.metaVals.length == 23 do
    throw s!"fixed-ixvm tables: meta must have 23 rows, got {t.metaVals.length}"
  unless t.metaVals.all (· < p) do
    throw "fixed-ixvm tables: meta entry exceeds Goldilocks modulus"
  unless t.nodes.length < p && t.nodes.all fun r => r.length == 4 && r.getD 0 10 < 10 && r.all (· < p) do
    throw "fixed-ixvm tables: invalid node row (expected 4 canonical fields with tag < 10)"
  unless t.ids.length < p && t.ids.all (· < p) do
    throw "fixed-ixvm tables: invalid id entry"
  unless t.lookups.length < p && t.lookups.all fun r => r.length == 3 && r.all (· < p) do
    throw "fixed-ixvm tables: invalid lookup row (expected 3 canonical fields)"
  unless t.circuits.length < p && t.circuits.all fun r => r.length == 13 && r.all (· < p) do
    throw "fixed-ixvm tables: invalid circuit row (expected 13 canonical fields)"
  unless t.tlimbs.length == 19 + 7 * t.circuits.length && t.tlimbs.length < p &&
      t.tlimbs.all fun r => r.length == 8 && r.all (· < 256) do
    throw s!"fixed-ixvm tables: invalid tlimbs (expected {19 + 7 * t.circuits.length} rows of 8 bytes)"
  unless (t.prepCap.length == 0 || t.prepCap.length == 4) &&
      t.prepCap.all fun r => r.length == 8 && r.all (· < 256) do
    throw s!"fixed-ixvm tables: invalid prep_cap (expected 0 or 4 rows of 8 bytes, got {t.prepCap.length})"
  unless t.weights.length == t.circuits.length && t.weights.all (· < p) do
    throw s!"fixed-ixvm tables: invalid weights (expected {t.circuits.length} canonical fields)"
  unless t.romWidths.length < p && t.romWidths.all (· < p) do
    throw "fixed-ixvm tables: invalid rom_widths entry"
  unless t.metaVals[16]? == some t.circuits.length do
    throw s!"fixed-ixvm tables: meta[16] disagrees with circuits.length ({t.circuits.length})"
  unless t.metaVals[17]? == some t.tlimbs.length do
    throw s!"fixed-ixvm tables: meta[17] disagrees with tlimbs.length ({t.tlimbs.length})"
  unless t.metaVals[18]? == some (if t.prepCap.length == 4 then 1 else 0) do
    throw "fixed-ixvm tables: meta[18] disagrees with prep_cap presence"
  unless t.metaVals[21]? == some t.romWidths.length do
    throw s!"fixed-ixvm tables: meta[21] disagrees with rom_widths.length ({t.romWidths.length})"
  unless t.metaVals[22]? == some t.lookups.length do
    throw s!"fixed-ixvm tables: meta[22] disagrees with lookups.length ({t.lookups.length})"
  unless t.isWellFormed do
    throw "fixed-ixvm tables: well-formedness check failed"
  pure ()

private def parseJsonNat (ctx : String) (j : Lean.Json) : Except String Nat :=
  match j.getNat? with
  | .ok n => .ok n
  | .error e => .error s!"fixed-ixvm tables: {ctx}: expected Nat ({e})"

private def parseJsonNatList (ctx : String) (j : Lean.Json) : Except String (List Nat) := do
  let arr ← match j.getArr? with
    | .ok a => .ok a
    | .error e => .error s!"fixed-ixvm tables: {ctx}: expected array ({e})"
  arr.toList.mapM (parseJsonNat ctx)

private def parseJsonNatMatrix (ctx : String) (j : Lean.Json) : Except String (List (List Nat)) := do
  let arr ← match j.getArr? with
    | .ok a => .ok a
    | .error e => .error s!"fixed-ixvm tables: {ctx}: expected array of arrays ({e})"
  arr.toList.mapM (parseJsonNatList ctx)

private def reqJsonField (j : Lean.Json) (key : String) : Except String Lean.Json :=
  match j.getObjVal? key with
  | .ok v => .ok v
  | .error _ => .error s!"fixed-ixvm tables: missing required field '{key}'"

/-- Parse and validate a `FlatFixedTables` from JSON (`ixcc-aiur/fixed-ixvm-tables/1`). -/
def FlatFixedTables.fromJson? (j : Lean.Json) : Except String FlatFixedTables := do
  let fmtJ ← reqJsonField j "format"
  let fmt ← match fmtJ.getStr? with
    | .ok s => .ok s
    | .error e => .error s!"fixed-ixvm tables: format: {e}"
  unless fmt == flatFixedTablesFormat do
    throw s!"fixed-ixvm tables: unsupported format '{fmt}' (expected '{flatFixedTablesFormat}')"
  let metaVals ← parseJsonNatList "meta" (← reqJsonField j "meta")
  let nodes ← parseJsonNatMatrix "nodes" (← reqJsonField j "nodes")
  let ids ← parseJsonNatList "ids" (← reqJsonField j "ids")
  let lookups ← parseJsonNatMatrix "lookups" (← reqJsonField j "lookups")
  let circuits ← parseJsonNatMatrix "circuits" (← reqJsonField j "circuits")
  let tlimbs ← parseJsonNatMatrix "tlimbs" (← reqJsonField j "tlimbs")
  let prepCap ← parseJsonNatMatrix "prep_cap" (← reqJsonField j "prep_cap")
  let weights ← parseJsonNatList "weights" (← reqJsonField j "weights")
  let romWidths ← parseJsonNatList "rom_widths" (← reqJsonField j "rom_widths")
  let tbl : FlatFixedTables := {
    metaVals, nodes, ids, lookups, circuits, tlimbs, prepCap, weights, romWidths
  }
  tbl.validate
  pure tbl

/-- Load and validate a `FlatFixedTables` JSON file from disk. -/
def FlatFixedTables.loadJsonFile (path : System.FilePath) : IO FlatFixedTables := do
  let text ← IO.FS.readFile path
  let j ← IO.ofExcept <| (Lean.Json.parse text).mapError fun e =>
    s!"fixed-ixvm tables: JSON parse error in {path}: {e}"
  IO.ofExcept (FlatFixedTables.fromJson? j)

/-! ## Section 2: Nine `fixed_ixvm.*` Intrinsics & `FixedIxvmKey` Aiur Module -/

/-- The nine read-only verifying-key table lookup intrinsics. -/
inductive FixedIxvmOp where
  | metaVal
  | node
  | id
  | lookup
  | circuit
  | tlimb
  | prepCap
  | weight
  | romWidth
  deriving BEq, DecidableEq, Repr, Inhabited

def FixedIxvmOp.all : List FixedIxvmOp :=
  [.metaVal, .node, .id, .lookup, .circuit, .tlimb, .prepCap, .weight, .romWidth]

def FixedIxvmOp.intrinsicName : FixedIxvmOp → String
  | .metaVal => "fixed_ixvm.meta"
  | .node => "fixed_ixvm.node"
  | .id => "fixed_ixvm.id"
  | .lookup => "fixed_ixvm.lookup"
  | .circuit => "fixed_ixvm.circuit"
  | .tlimb => "fixed_ixvm.tlimb"
  | .prepCap => "fixed_ixvm.prep_cap"
  | .weight => "fixed_ixvm.weight"
  | .romWidth => "fixed_ixvm.rom_width"

def FixedIxvmOp.ofIntrinsicName? : String → Option FixedIxvmOp
  | "fixed_ixvm.meta" => some .metaVal
  | "fixed_ixvm.node" => some .node
  | "fixed_ixvm.id" => some .id
  | "fixed_ixvm.lookup" => some .lookup
  | "fixed_ixvm.circuit" => some .circuit
  | "fixed_ixvm.tlimb" => some .tlimb
  | "fixed_ixvm.prep_cap" => some .prepCap
  | "fixed_ixvm.weight" => some .weight
  | "fixed_ixvm.rom_width" => some .romWidth
  | _ => none

def FixedIxvmOp.stem : FixedIxvmOp → String
  | .metaVal => "meta"
  | .node => "node"
  | .id => "id"
  | .lookup => "lookup"
  | .circuit => "circuit"
  | .tlimb => "tlimb"
  | .prepCap => "prep_cap"
  | .weight => "weight"
  | .romWidth => "rom_width"

def FixedIxvmOp.inputTableName (op : FixedIxvmOp) : String := op.stem ++ "_inputs"
def FixedIxvmOp.valueTableName (op : FixedIxvmOp) : String := op.stem ++ "_values"
def FixedIxvmOp.mapLocalName (op : FixedIxvmOp) : String := "key_" ++ op.stem
def FixedIxvmOp.getterLocalName (op : FixedIxvmOp) : String := "get_" ++ op.stem

def FixedIxvmOp.qInputTable (op : FixedIxvmOp) : String :=
  fixedIxvmModuleName ++ "::" ++ op.inputTableName

def FixedIxvmOp.qValueTable (op : FixedIxvmOp) : String :=
  fixedIxvmModuleName ++ "::" ++ op.valueTableName

def FixedIxvmOp.qMapName (op : FixedIxvmOp) : String :=
  fixedIxvmModuleName ++ "::" ++ op.mapLocalName

def FixedIxvmOp.qGetterName (op : FixedIxvmOp) : String :=
  fixedIxvmModuleName ++ "::" ++ op.getterLocalName

def FixedIxvmOp.valueTy : FixedIxvmOp → Lower.Ty
  | .metaVal | .id | .weight | .romWidth => .field
  | .node => .array .field 4
  | .lookup => .array .field 3
  | .circuit => .array .field 13
  | .tlimb | .prepCap => .array .field 8

/-- Row count of `op` in `tbl`. -/
def FixedIxvmOp.rowCount (tbl : FlatFixedTables) : FixedIxvmOp → Nat
  | .metaVal => tbl.metaVals.length
  | .node => tbl.nodes.length
  | .id => tbl.ids.length
  | .lookup => tbl.lookups.length
  | .circuit => tbl.circuits.length
  | .tlimb => tbl.tlimbs.length
  | .prepCap => tbl.prepCap.length
  | .weight => tbl.weights.length
  | .romWidth => tbl.romWidths.length

/-- Unelaborated index rows `[(0,), ..., (n-1,)]` for an indexed static table. -/
def indexRowsExpr (n : Nat) : List (Generic.Expr Nat) :=
  (List.range n).map fun i => .tuple [.literal i]

/-- Elaborated index rows `[(0,), ..., (n-1,)]` over field `F`. -/
def indexRowsConst (F : Type) [NatCast F] (n : Nat) : List (Aiur.Constant F) :=
  (List.range n).map fun i => .tuple [.field (i : F)]

/-- Unelaborated value rows for `op` from `tbl`. -/
def FixedIxvmOp.valueRowsExpr (tbl : FlatFixedTables) : FixedIxvmOp → List (Generic.Expr Nat)
  | .metaVal => tbl.metaVals.map .literal
  | .node => tbl.nodes.map fun r => .array (r.map .literal)
  | .id => tbl.ids.map .literal
  | .lookup => tbl.lookups.map fun r => .array (r.map .literal)
  | .circuit => tbl.circuits.map fun r => .array (r.map .literal)
  | .tlimb => tbl.tlimbs.map fun r => .array (r.map .literal)
  | .prepCap => tbl.prepCap.map fun r => .array (r.map .literal)
  | .weight => tbl.weights.map .literal
  | .romWidth => tbl.romWidths.map .literal

/-- Elaborated value rows for `op` over field `F` from `tbl`. -/
def FixedIxvmOp.valueRowsConst (F : Type) [NatCast F] (tbl : FlatFixedTables) :
    FixedIxvmOp → List (Aiur.Constant F)
  | .metaVal => tbl.metaVals.map fun v => .field (v : F)
  | .node => tbl.nodes.map fun r => .tuple (r.map fun v => .field (v : F))
  | .id => tbl.ids.map fun v => .field (v : F)
  | .lookup => tbl.lookups.map fun r => .tuple (r.map fun v => .field (v : F))
  | .circuit => tbl.circuits.map fun r => .tuple (r.map fun v => .field (v : F))
  | .tlimb => tbl.tlimbs.map fun r => .tuple (r.map fun v => .field (v : F))
  | .prepCap => tbl.prepCap.map fun r => .tuple (r.map fun v => .field (v : F))
  | .weight => tbl.weights.map fun v => .field (v : F)
  | .romWidth => tbl.romWidths.map fun v => .field (v : F)

/-- Inline getter `inline fn get_<stem>(index: Field) -> <valueTy> { key_<stem>(index) }`. -/
def FixedIxvmOp.getterFn (op : FixedIxvmOp) : Fn :=
  { name := op.getterLocalName
    params := [("index", .field)]
    result := op.valueTy
    isInline := true
    body := callE op.mapLocalName [vE "index"] }

/-- Expected elaborated body of `FixedIxvmKey::get_<stem>` inside `Generic.Source F`. -/
def FixedIxvmOp.expectedGetterBody (F : Type) (op : FixedIxvmOp) : Generic.Expr F :=
  .call op.qMapName (some []) [.var "index"]

/-- Build the `FixedIxvmKey` Aiur module containing all 18 tables, 9 maps, and 9 inline getters. -/
def fixedIxvmModule (tbl : FlatFixedTables) : Aiur.Modules.Program Nat :=
  let tables : List (Generic.Table Nat) := FixedIxvmOp.all.flatMap fun op =>
    ([ { name := op.inputTableName
         rowType := .tuple [.field]
         rows := indexRowsExpr (op.rowCount tbl) },
       { name := op.valueTableName
         rowType := op.valueTy
         rows := op.valueRowsExpr tbl } ] : List (Generic.Table Nat))
  let maps : List Generic.MapDecl := FixedIxvmOp.all.map fun op =>
    { name := op.mapLocalName
      params := [("index", .field)]
      result := op.valueTy
      input := op.inputTableName
      output := op.valueTableName }
  let functions : List Fn := FixedIxvmOp.all.map FixedIxvmOp.getterFn
  { modules := [{
      name := fixedIxvmModuleName
      body := .definitions { program := { functions, tables, maps } }
    }] }

/-! ## Section 3: Adaptive `fixed_ixvm.*` Intrinsic Lowering -/

/-- Lowering descriptor for a struct-returning `fixed_ixvm.*` op (`lookup`, `circuit`, `tlimb`,
`prep_cap`). -/
structure FixedStructTarget where
  enumName : String
  ctorName : String
  fieldTypes : List Lower.Ty
  boxed : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One constructor arm (`cidx ∈ 0..9`) of `StarkWire.SysNode`. -/
structure FixedNodeArm where
  cidx : Nat
  ctorName : String
  fieldTypes : List Lower.Ty
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Lowering descriptor for `fixed_ixvm.node` returning `StarkWire.SysNode` (`cidx = 0..9`). -/
structure FixedNodeTarget where
  enumName : String
  arms : List FixedNodeArm
  boxed : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Target return representation for one `fixed_ixvm.*` intrinsic site. -/
inductive FixedRetTarget where
  | scalar (ty : Lower.Ty)
  | struct (target : FixedStructTarget)
  | node (target : FixedNodeTarget)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Resolved lowering binding for one scheduled `@[circuit_intrinsic "fixed_ixvm.*"]` function. -/
structure FixedIxvmBinding where
  funId : IxCC.Fir.FunId
  fnName : String
  op : FixedIxvmOp
  idxIsLimbs : Bool
  retTarget : FixedRetTarget
  deriving BEq, DecidableEq, Repr, Inhabited

private def isFieldOrLimbsTy (ty : Lower.Ty) : Bool :=
  ty == .field || ty == limbsTy

private def unwrapNamedTy? : Lower.Ty → Option (String × Bool)
  | .named nm [] => some (nm, false)
  | .ptr (.named nm []) => some (nm, true)
  | _ => none

private def resolveStructTarget? (enums : List Generic.EnumDecl) (expectedFields : Nat)
    (retTy : Lower.Ty) : Option FixedStructTarget := do
  let (enumName, boxed) ← unwrapNamedTy? retTy
  let ed ← enums.find? (·.name == enumName)
  guard ed.typeParams.isEmpty
  match ed.constructors with
  | [ctor] =>
    guard (ctor.fields.length == expectedFields && ctor.fields.all isFieldOrLimbsTy)
    pure { enumName, ctorName := ctor.name, fieldTypes := ctor.fields, boxed }
  | _ => none

private def ctorNameToDecl? (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (ctorName : String) : Option (IxCC.Src.CId × Nat) :=
  let rec go (idx : Nat) : List IxCC.Lam.CtorInfo → Option (IxCC.Src.CId × Nat)
    | [] => none
    | ci :: rest =>
      if Lower.ctorNameOf idx ci.key == ctorName then
        match ci.key with
        | .src cid =>
          match src.decl? cid with
          | some (.ctor _ _ ind cidx _ _ _) => some (ind, cidx)
          | _ => none
        | _ => none
      else go (idx + 1) rest
  go 0 P.ctors

private def resolveNodeTarget? (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (enums : List Generic.EnumDecl) (retTy : Lower.Ty) : Option FixedNodeTarget := do
  let (enumName, boxed) ← unwrapNamedTy? retTy
  let ed ← enums.find? (·.name == enumName)
  guard ed.typeParams.isEmpty
  let tagged ← ed.constructors.mapM fun c => do
    let (ind, cidx) ← ctorNameToDecl? src P c.name
    pure (ind, cidx, c)
  let some (ind0, _, _) := tagged.head? | none
  guard (tagged.all fun (ind, _, _) => ind == ind0)
  let arms ← (List.range 10).mapM fun cidx => do
    let expectedArity ← sysNodeCtorArity cidx
    let (_, _, c) ← tagged.find? fun (_, idx, _) => idx == cidx
    guard (c.fields.length == expectedArity && c.fields.all isFieldOrLimbsTy)
    pure { cidx, ctorName := c.name, fieldTypes := c.fields : FixedNodeArm }
  pure { enumName, arms, boxed }

/-- Resolve the `FixedRetTarget` for `op` given the lowered return type `retTy`. -/
def resolveRetTarget? (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (enums : List Generic.EnumDecl) (op : FixedIxvmOp) (retTy : Lower.Ty) : Option FixedRetTarget :=
  match op with
  | .metaVal | .id | .weight | .romWidth =>
    if isFieldOrLimbsTy retTy then some (.scalar retTy) else none
  | .lookup => (resolveStructTarget? enums 3 retTy).map .struct
  | .circuit => (resolveStructTarget? enums 13 retTy).map .struct
  | .tlimb | .prepCap => (resolveStructTarget? enums 8 retTy).map .struct
  | .node => (resolveNodeTarget? src P enums retTy).map .node

/-- Wrap `inner` in `let _fv<i> = _frow[offset + i]` bindings for every `limbsTy` field, passing
each field either directly as `_frow[offset + i]` or via `GoldilocksLimbMul.fastEncodeExpr`. -/
def buildCtorFromRow (enumName ctorName : String) (boxed : Bool) (offset : Nat)
    (fieldTypes : List Lower.Ty) : Expr :=
  let args := fieldTypes.mapIdx fun j ft =>
    if ft == .field then .index (vE "_frow") (offset + j)
    else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{j}")
  let base : Expr := .construct enumName (some []) ctorName args
  let ret : Expr := if boxed then .store base else base
  (fieldTypes.mapIdx fun j ft => (j, ft)).foldr (init := ret) fun (j, ft) acc =>
    if ft == .field then acc
    else letE s!"_fv{j}" (.index (vE "_frow") (offset + j)) acc

/-- Wrap `inner` in canonical limb decoding + `assert_eq!(_ok, 1)` when the index parameter is a
`Limbs` value, rejecting indices `≥ p_GL` instead of reducing modulo `p_GL`. -/
def wrapLimbIndex (idxVar : String) (inner : Expr) : Expr :=
  .letValue (.tuple [.bind "_ok", .bind "_fidx"])
    (callE GoldilocksLimbMul.glDecodePrimName [vE idxVar])
    (seqE (.builtin (.assertEq (assertion "fixed ixvm: non-canonical limb index"))
        [vE "_ok", litE 1])
      inner)

/-- Core lookup body given a field-typed index expression `idxE`. -/
def fixedIxvmOpCore (b : FixedIxvmBinding) (idxE : Expr) : Expr :=
  let lookupCall : Expr := callE b.op.qGetterName [idxE]
  match b.retTarget with
  | .scalar ty =>
    if ty == .field then lookupCall
    else letE "_fv" lookupCall (GoldilocksLimbMul.fastEncodeExpr (vE "_fv"))
  | .struct t =>
    letE "_frow" lookupCall (buildCtorFromRow t.enumName t.ctorName t.boxed 0 t.fieldTypes)
  | .node t =>
    let arms : List (Pat × Expr) := t.arms.map fun a =>
      let pat : Pat := if a.cidx < 9 then .literal a.cidx else .wildcard
      (pat, buildCtorFromRow t.enumName a.ctorName t.boxed 1 a.fieldTypes)
    letE "_frow" lookupCall (matchE (.index (vE "_frow") 0) arms)

/-- Lowered Aiur body for a single `fixed_ixvm.*` binding with index parameter `idxVar`. -/
def fixedIxvmOpBody (b : FixedIxvmBinding) (idxVar : String) : Expr :=
  if b.idxIsLimbs then
    wrapLimbIndex idxVar (fixedIxvmOpCore b (vE "_fidx"))
  else
    fixedIxvmOpCore b (vE idxVar)

private def funAddress? (src : IxCC.Src.Program) (fd : IxCC.Fir.Fun) : Option IxCC.Ixon.Address :=
  match fd.key with
  | .const cid _ => (src.entry? cid).map (·.addr)
  | _ => none

private def matchFixedFn? (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (enums : List Generic.EnumDecl) (fid : IxCC.Fir.FunId) (op : FixedIxvmOp) (fnDef : Fn) :
    Option FixedIxvmBinding := do
  guard fnDef.typeParams.isEmpty
  match fnDef.params with
  | [(fkVar, _), (idxVar, idxTy)] =>
    guard (fkVar != idxVar && idxVar != "_fv" && idxVar != "_frow" &&
      idxVar != "_ok" && idxVar != "_fidx" && isFieldOrLimbsTy idxTy)
    let retTarget ← resolveRetTarget? src P enums op fnDef.result
    pure {
      funId := fid
      fnName := fnDef.name
      op
      idxIsLimbs := idxTy == limbsTy
      retTarget
    }
  | _ => none

/-- Resolve all scheduled `fixed_ixvm.*` intrinsic bindings in `P` against `fns` and `enums`. -/
def resolveFixedIxvmBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Generic.EnumDecl) : List FixedIxvmBinding :=
  P.funList.filterMap fun (fid, fd) => do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    let intrName ← fs.intrinsic
    let op ← FixedIxvmOp.ofIntrinsicName? intrName
    let nm := funName fid
    let fnDef ← fns.find? (·.name == nm)
    matchFixedFn? src P enums fid op fnDef

/-- Fail-closed validation of `tbl` and every scheduled `fixed_ixvm.*` function in `P`. -/
def validateFixedIxvmBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Generic.EnumDecl) (tbl : FlatFixedTables) : Except String Unit := do
  tbl.validate
  for (fid, fd) in P.funList do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    if let some intrName := fs.intrinsic then
      if let some op := FixedIxvmOp.ofIntrinsicName? intrName then
        let nm := funName fid
        match fns.find? (·.name == nm) with
        | none =>
          throw s!"fixed-ixvm intrinsic '{intrName}' on {nm}: lowered function missing"
        | some fnDef =>
          if (matchFixedFn? src P enums fid op fnDef).isNone then
            let enumDiag := match unwrapNamedTy? fnDef.result with
              | some (enm, boxed) =>
                match enums.find? (fun (e : Generic.EnumDecl) => e.name == enm) with
                | some ed => s!", enum={enm}(boxed={boxed}, ctors={reprStr ed.constructors})"
                | none => s!", enum={enm}(missing)"
              | none => ""
            throw s!"fixed-ixvm intrinsic '{intrName}' on {nm} failed signature/enum match: \
              params={reprStr fnDef.params}, result={reprStr fnDef.result}{enumDiag}"

/-- Lower a single function `g`: replace its body iff `g.name` is bound in `bindings`. -/
def lowerFixedIxvmFn (bindings : List FixedIxvmBinding) (g : Fn) : Fn :=
  match bindings.find? (·.fnName == g.name) with
  | some b =>
    match g.params with
    | [_, (idxVar, _)] => { g with body := fixedIxvmOpBody b idxVar }
    | _ => g
  | none => g

/-- Replace only bound `fixed_ixvm.*` function bodies in `fns`, preserving every unbound function
verbatim. -/
def lowerFixedIxvmFns (bindings : List FixedIxvmBinding) (fns : List Fn) : List Fn :=
  if bindings.isEmpty then fns else fns.map (lowerFixedIxvmFn bindings)

private theorem find?_eq_none_of_forall_ne {bindings : List FixedIxvmBinding} {nm : String}
    (h : ∀ b ∈ bindings, b.fnName ≠ nm) :
    bindings.find? (·.fnName == nm) = none := by
  induction bindings with
  | nil => rfl
  | cons b rest ih =>
    have hne : (b.fnName == nm) = false := beq_false_of_ne (h b List.mem_cons_self)
    simp only [List.find?_cons, hne]
    exact ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

/-- Every unbound function in `fns` is preserved verbatim by `lowerFixedIxvmFns`. -/
theorem lowerFixedIxvmFns_preserves_unbound {bindings : List FixedIxvmBinding} {fns : List Fn}
    {g : Fn} (hg : g ∈ fns) (hunb : ∀ b ∈ bindings, b.fnName ≠ g.name) :
    g ∈ lowerFixedIxvmFns bindings fns := by
  unfold lowerFixedIxvmFns
  split
  · exact hg
  · apply List.mem_map.mpr
    refine ⟨g, hg, ?_⟩
    unfold lowerFixedIxvmFn
    rw [find?_eq_none_of_forall_ne hunb]

/-! ## Section 4: Demand Detection & Decidable Prepared-World Check -/

mutual
  private def exprUsesFixedIxvm : Expr → Bool
    | .call nm _ xs => nm.startsWith (fixedIxvmModuleName ++ "::") || exprListUsesFixedIxvm xs
    | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
    | .record _ xs | .update _ xs | .builtin _ xs => exprListUsesFixedIxvm xs
    | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
    | .store x | .load x | .hint _ x _ | .neg x => exprUsesFixedIxvm x
    | .binary _ x y => exprUsesFixedIxvm x || exprUsesFixedIxvm y
    | .letValue _ x b => exprUsesFixedIxvm x || exprUsesFixedIxvm b
    | .matchValue s arms => exprUsesFixedIxvm s || armsUseFixedIxvm arms
    | .literal _ | .var _ | .global _ _ | .control _ _ => false

  private def exprListUsesFixedIxvm : List Expr → Bool
    | [] => false
    | x :: xs => exprUsesFixedIxvm x || exprListUsesFixedIxvm xs

  private def armsUseFixedIxvm : List (Pat × Expr) → Bool
    | [] => false
    | (_, b) :: rest => exprUsesFixedIxvm b || armsUseFixedIxvm rest
end

/-- True iff any function in `fns` calls into `FixedIxvmKey::*`. -/
def usesFixedIxvmLibrary (fns : List Fn) : Bool :=
  fns.any fun f => exprUsesFixedIxvm f.body

/-- Check one `FixedIxvmOp`'s map, input table, value table, and inline getter in `s`. -/
def checkFixedIxvmOp {F : Type} [Field F] [DecidableEq F]
    (s : Generic.Source F) (tbl : FlatFixedTables) (op : FixedIxvmOp) : Bool :=
  World.checkNoFunction s op.qMapName &&
  World.checkMap s op.qMapName op.qInputTable op.qValueTable &&
  World.checkTable s op.qInputTable (indexRowsConst F (op.rowCount tbl)) &&
  World.checkTable s op.qValueTable (op.valueRowsConst F tbl) &&
  match s.program.findFunction? op.qGetterName with
  | some f =>
    f.typeParams.isEmpty &&
    (f.params.map Prod.fst == ["index"]) &&
    (f.body == op.expectedGetterBody F)
  | none => false

/-- Decidable prepared-world check verifying `tbl.isWellFormed` and all nine
`FixedIxvmKey::key_*` / `FixedIxvmKey::get_*` tables, maps, and getters in `s`. -/
def checkFixedIxvmWorld {F : Type} [Field F] [DecidableEq F]
    (s : Generic.Source F) (tbl : FlatFixedTables) : Bool :=
  tbl.isWellFormed &&
  FixedIxvmOp.all.all (checkFixedIxvmOp s tbl)

/-! ## Section 5: Plainness & Elaboration Smoke Check -/

private theorem isPlainExpr_fastEncodeVar (nm : String) :
    isPlainExpr (GoldilocksLimbMul.fastEncodeExpr (vE nm)) = true :=
  rfl

private theorem isPlainList_of_forall {xs : List Expr} (h : ∀ x ∈ xs, isPlainExpr x = true) :
    isPlainList xs = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [isPlainList, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem isPlainList_buildCtorArgs (offset : Nat) (fieldTypes : List Lower.Ty) :
    isPlainList (fieldTypes.mapIdx fun j ft =>
      if ft == .field then .index (vE "_frow") (offset + j)
      else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{j}")) = true := by
  apply isPlainList_of_forall
  intro e he
  obtain ⟨j, _, rfl⟩ := List.mem_mapIdx.mp he
  split
  · rfl
  · exact isPlainExpr_fastEncodeVar _

private theorem isPlainExpr_buildCtorFromRow (enumName ctorName : String) (boxed : Bool)
    (offset : Nat) (fieldTypes : List Lower.Ty) :
    isPlainExpr (buildCtorFromRow enumName ctorName boxed offset fieldTypes) = true := by
  unfold buildCtorFromRow
  have hbase : isPlainExpr (if boxed then .store (.construct enumName (some []) ctorName
      (fieldTypes.mapIdx fun j ft =>
        if ft == .field then .index (vE "_frow") (offset + j)
        else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{j}")))
      else .construct enumName (some []) ctorName
      (fieldTypes.mapIdx fun j ft =>
        if ft == .field then .index (vE "_frow") (offset + j)
        else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{j}"))) = true := by
    cases boxed
    · exact isPlainList_buildCtorArgs offset fieldTypes
    · exact isPlainList_buildCtorArgs offset fieldTypes
  generalize (fieldTypes.mapIdx fun j ft => (j, ft)) = pairs
  induction pairs with
  | nil => exact hbase
  | cons p rest ih =>
    simp only [List.foldr_cons]
    split
    · exact ih
    · simp only [letE, isPlainExpr, vE, Bool.and_eq_true]
      exact ⟨trivial, ih⟩

private theorem isPlainExpr_fixedIxvmOpCore (b : FixedIxvmBinding) (idxName : String) :
    isPlainExpr (fixedIxvmOpCore b (vE idxName)) = true := by
  unfold fixedIxvmOpCore
  have hlookup : isPlainExpr (callE b.op.qGetterName [vE idxName]) = true := rfl
  cases hrt : b.retTarget with
  | scalar ty =>
    dsimp only
    split
    · exact hlookup
    · simp only [letE, isPlainExpr, Bool.and_eq_true]
      exact ⟨hlookup, isPlainExpr_fastEncodeVar "_fv"⟩
  | struct t =>
    simp only [letE, isPlainExpr, Bool.and_eq_true]
    exact ⟨hlookup, isPlainExpr_buildCtorFromRow _ _ _ _ _⟩
  | node t =>
    have harms : isPlainArms (t.arms.map fun a =>
        (if a.cidx < 9 then Generic.Pattern.literal a.cidx else Generic.Pattern.wildcard,
         buildCtorFromRow t.enumName a.ctorName t.boxed 1 a.fieldTypes)) = true := by
      induction t.arms with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.map_cons, isPlainArms, Bool.and_eq_true]
        exact ⟨isPlainExpr_buildCtorFromRow _ _ _ _ _, ih⟩
    simp only [letE, matchE, vE, isPlainExpr, Bool.and_eq_true]
    exact ⟨hlookup, trivial, harms⟩

/-- Every lowered `fixed_ixvm.*` body is strictly plain (`Lower.isPlainExpr = true`). -/
theorem isPlainExpr_fixedIxvmOpBody (b : FixedIxvmBinding) (idxVar : String) :
    isPlainExpr (fixedIxvmOpBody b idxVar) = true := by
  unfold fixedIxvmOpBody
  cases b.idxIsLimbs
  · exact isPlainExpr_fixedIxvmOpCore b idxVar
  · exact isPlainExpr_fixedIxvmOpCore b "_fidx"

private def smokeTables : FlatFixedTables :=
  { metaVals := [1, 2, 3, 4, 5, 6, 7, 8, 2, 0, 2, 3, 50, 16, 16, 1, 0, 19, 0, 0, 3, 0, 0]
    nodes := [[0, 42, 0, 0], [3, 0, 0, 0]]
    ids := [0, 1]
    lookups := []
    circuits := []
    tlimbs := List.replicate 19 [0, 0, 0, 0, 0, 0, 0, 0]
    prepCap := []
    weights := []
    romWidths := [] }

private def smokePreparedCheck : Bool :=
  let entryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "Smoke"
        body := .definitions { program := {
          functions := [{
            name := "entry"
            params := [("i", .field)]
            result := .field
            body :=
              letE "a" (callE "FixedIxvmKey::get_meta" [vE "i"]) <|
              letE "b" (callE "FixedIxvmKey::get_node" [vE "i"]) <|
              letE "c" (callE "FixedIxvmKey::get_id" [vE "i"]) <|
              letE "d" (callE "FixedIxvmKey::get_lookup" [vE "i"]) <|
              letE "e" (callE "FixedIxvmKey::get_circuit" [vE "i"]) <|
              letE "f" (callE "FixedIxvmKey::get_tlimb" [vE "i"]) <|
              letE "g" (callE "FixedIxvmKey::get_prep_cap" [vE "i"]) <|
              letE "h" (callE "FixedIxvmKey::get_weight" [vE "i"]) <|
              letE "k" (callE "FixedIxvmKey::get_rom_width" [vE "i"]) <|
              .binary .add (vE "a") (vE "c")
          }]
        } }
      }] }
  let modProg : Aiur.Modules.Program (ZMod FieldLower.goldilocksModulus) :=
    ((fixedIxvmModule smokeTables).append entryMod).toField (ZMod FieldLower.goldilocksModulus)
  match Aiur.Modules.prepareWithKey ZMod.val modProg ["Smoke::entry"] with
  | .ok prep => checkFixedIxvmWorld prep.environment.source smokeTables
  | .error _ => false

#guard smokeTables.isWellFormed == true
#guard smokePreparedCheck == true

/-- info: 'IxCC.AiurBackend.FixedIxvmLink.lowerFixedIxvmFns_preserves_unbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFixedIxvmFns_preserves_unbound

/-- info: 'IxCC.AiurBackend.FixedIxvmLink.isPlainExpr_fixedIxvmOpBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isPlainExpr_fixedIxvmOpBody

end IxCC.AiurBackend.FixedIxvmLink

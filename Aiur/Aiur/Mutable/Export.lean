import Aiur.Mutable.Execution
import Aiur.Execution.Encode
import Aiur.Artifact
import Lean.Data.Json

set_option backward.do.legacy false

/-! # Mutable Aiur Binary (`.ixa`) and JSON Exporter (`Aiur.Mutable.Export`)

Rust-compatible binary `.ixa` and JSON serialization for Mutable Aiur bytecode:
- Binary `.ixa` matches `crates/aiur/src/artifact.rs` byte-for-byte (`Type` tags 0..5,
  `Instruction` opcodes 0..23, program version 3 with global `no_memoize` after `modulus`
  and per-function `is_mutable` after `code`, pooled table rows, and `IXAIURP\0` package envelope).
- JSON (`toJson`) matches `crates/aiur/src/bytecode.rs` (`serde_json::from_str::<aiur::Program<u64>>`)
  and `crates/aiur/src/value.rs` (`IoType`).
-/

namespace Aiur.Mutable

open Aiur.Ixon Aiur.Execution Lean

/-- Program bytecode version: version 3 when `noMemoize`, any mutable function, or any
slice op/type is present (writing a program-level `no_memoize` byte right after `modulus`
and a per-function `is_mutable` byte after `code`), version 2 otherwise. -/
def mutBytecodeVersion (bc : MutBytecode F) : Nat :=
  if bc.needsV3 then 3 else 2

/-- Binary v3 per-function flags byte matching `crates/aiur/src/artifact.rs`:
`0x00` pure, `0x01` mutable. -/
def mutFunctionFlags (fn : MutBytecodeFunction F) : UInt8 :=
  if fn.isMutable then 1 else 0

/-- Resolved public boundary entry matching `aiur::bytecode::Entry`. -/
structure MutEntryInterface where
  name : String
  function : Nat
  inputs : List IOType
  output : Option IOType
  deriving Repr, BEq

private def ioTypeOfMutTyWith (resolve : String → Option IOType) : MutTy → Option IOType
  | .field => some .field
  | .ptr _ | .mutPtr _ | .mutSlice _ => none
  | .tuple items => (.tuple ·) <$> items.mapM (ioTypeOfMutTyWith resolve)
  | .enum name => resolve name
termination_by type => sizeOf type

/-- Derive an `IOType` from a pointer-free `MutTy`. Pointer and mutable-pointer types return `none`.
Only enum expansion consumes `depth`, so arbitrarily nested tuples never exhaust `depth = decls.length + 1`. -/
def ioTypeOfMutTy (decls : MutDeclarations) : Nat → MutTy → Option IOType
  | 0, type => ioTypeOfMutTyWith (fun _ => none) type
  | depth + 1, type =>
      ioTypeOfMutTyWith (fun name => do
        let decl ← decls.findEnum? name
        let ctors ← decl.constructors.mapM fun ctor => do
          let fields ← ctor.fields.mapM (ioTypeOfMutTy decls depth)
          return (ctor.name, fields)
        return .enum name ctors) type

private def callableSignature? (bc : MutBytecode F) (idx : Nat) :
    Option (List MutTy × MutTy) :=
  match bc.functions[idx]? with
  | some fn => some (fn.params, fn.result)
  | none =>
      (bc.maps[idx - bc.functions.length]?).map fun m => (m.params, m.result)

/-- Resolve all bytecode entrypoints to their public `IOType` interfaces. -/
def resolveEntries (bc : MutBytecode F) : Except String (List MutEntryInterface) :=
  let fuel := bc.enums.length + 1
  bc.entries.mapM fun (name, fnIdx) => do
    let some (params, result) := callableSignature? bc fnIdx
      | throw s!"invalid entry function ID {fnIdx} for '{name}'"
    let inputs ← params.mapM fun ty =>
      match ioTypeOfMutTy bc.enums fuel ty with
      | some ioTy => .ok ioTy
      | none => .error s!"entry '{name}' parameter contains pointers or invalid type"
    let output := ioTypeOfMutTy bc.enums fuel result
    return { name, function := fnIdx, inputs, output }

/-! ### Binary Ixon Encoding (matching `crates/aiur/src/artifact.rs`) -/

/-- Binary type tags: 0 field, 1 tuple, 2 ptr, 3 enum, 4 mutPtr, 5 mutSlice. -/
def putMutTy : MutTy → PutM Unit
  | .field => u8 0
  | .tuple items => do u8 1; list items.attach fun ⟨item, _⟩ => putMutTy item
  | .ptr target => do u8 2; putMutTy target
  | .enum name => do u8 3; str name
  | .mutPtr target => do u8 4; putMutTy target
  | .mutSlice target => do u8 5; putMutTy target
termination_by type => sizeOf type
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- Bounded binary type decoder corresponding to `putMutTy`. -/
def getMutTyAux : Nat → GetM MutTy
  | 0 => fail "type nesting exceeds the input"
  | fuel + 1 => do
      match ← getTag "type" 6 with
      | 0 => return .field
      | 1 => return .tuple (← getArray (getMutTyAux fuel)).toList
      | 2 => return .ptr (← getMutTyAux fuel)
      | 3 => return .enum (← getString)
      | 4 => return .mutPtr (← getMutTyAux fuel)
      | _ => return .mutSlice (← getMutTyAux fuel)

/-- Decode a binary type written by `putMutTy`. -/
def getMutTy : GetM MutTy := do getMutTyAux ((← remaining) + 1)

private def putMutTestsWith (putScalar : Nat → PutM Unit) (encode : F → Nat)
    (tests : List (MutRegister × F)) : PutM Unit :=
  list tests fun (register, value) => do nat register; putScalar (encode value)

/-- Binary instruction encoder covering opcodes 0..23, matching `crates/aiur/src/artifact.rs`. -/
def putMutInstructionWith (putScalar : Nat → PutM Unit) (encode : F → Nat) :
    MutInstruction F → PutM Unit
  | .literal dest value => do u8 0; nat dest; putScalar (encode value)
  | .copy dest source => do u8 1; nats dest; nats source
  | .neg dest source => do u8 2; nat dest; nat source
  | .binary dest op left right => do
      u8 3; nat dest
      u8 (match op with | .add => 0 | .sub => 1 | .mul => 2 | .div => 3)
      nat left; nat right
  | .guard tests message => do u8 4; putMutTestsWith putScalar encode tests; str message
  | .branch tests otherwise => do u8 5; putMutTestsWith putScalar encode tests; nat otherwise
  | .jump target => do u8 6; nat target
  | .call function args dest => do u8 7; nat function; nats args; nats dest
  | .store type value dest => do u8 8; putMutTy type; nats value; nat dest
  | .load type pointer dest => do u8 9; putMutTy type; nat pointer; nats dest
  | .hint type keyType key dest channel => do
      u8 10; str channel; putMutTy type; putMutTy keyType; nats key; nats dest
  | .assertEq left right assertion => do
      u8 11; nats left; nats right
      option assertion.message str
      bool assertion.runtimeCheck
  | .ret value => do u8 12; nats value
  | .fail message => do u8 13; str message
  | .ptrEq dest left right => do u8 14; nat dest; nat left; nat right
  | .alloc type values dest => do u8 15; putMutTy type; nats values; nat dest
  | .read type pointer dest => do u8 16; putMutTy type; nat pointer; nats dest
  | .write type pointer values => do u8 17; putMutTy type; nat pointer; nats values
  | .mutPtrEq dest left right => do u8 18; nat dest; nat left; nat right
  | .allocSlice type init len dest => do u8 19; putMutTy type; nats init; nat len; nats dest
  | .sliceLen type slice dest => do u8 20; putMutTy type; nats slice; nat dest
  | .sliceRead type slice index dest => do u8 21; putMutTy type; nats slice; nat index; nats dest
  | .sliceWrite type slice index values => do u8 22; putMutTy type; nats slice; nat index; nats values
  | .sliceSub type slice start len dest => do u8 23; putMutTy type; nats slice; nat start; nat len; nats dest

def putMutInstruction (encode : F → Nat) : MutInstruction F → PutM Unit :=
  putMutInstructionWith nat encode

/-- Encode the pooled `program` section (version 2 for pure slice-free memoized programs,
version 3 otherwise, writing a program-level `no_memoize` byte right after `modulus` and a
per-function `is_mutable` byte after `code`). -/
def putProgramSectionWithEncoding (bc : MutBytecode F) (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat) : PutM Unit := do
  let entries ← match resolveEntries bc with
    | .ok es => pure es
    | .error err => throw err
  let version := mutBytecodeVersion bc
  nat version
  encoding.putModulus modulus
  if version ≥ 3 then
    u8 (if bc.noMemoize then 1 else 0)
  let putScalar := encoding.putScalar modulus
  list bc.functions fun fn => do
    str fn.name
    list fn.params putMutTy
    putMutTy fn.result
    nat fn.registers
    array fn.code (putMutInstructionWith putScalar encode)
    if version ≥ 3 then
      u8 (mutFunctionFlags fn)
  list bc.enums fun decl => do
    str decl.name
    list decl.constructors fun c => do
      str c.name
      list c.fields putMutTy
  let (rows, indices) := rowPool (bc.tables.map fun table => table.rows.map (·.map encode))
  array rows fun row => list row putScalar
  list (bc.tables.zip indices) fun (table, idxs) => do
    str table.name
    putMutTy table.type
    nats idxs
  list bc.maps fun map => do
    str map.name
    list map.params putMutTy
    putMutTy map.result
    nat map.input
    nat map.output
  list entries fun entry => do
    str entry.name
    nat entry.function
    list entry.inputs putIOType
    option entry.output putIOType

def putProgramSection (bc : MutBytecode F) (modulus : Nat) (encode : F → Nat) : PutM Unit :=
  putProgramSectionWithEncoding bc .narrow modulus encode

/-- Encode the inline-row `program` section matching `aiur::artifact::program_bytes`. -/
def putProgramInline (bc : MutBytecode F) (modulus : Nat) (encode : F → Nat) : PutM Unit := do
  let entries ← match resolveEntries bc with
    | .ok es => pure es
    | .error err => throw err
  let version := mutBytecodeVersion bc
  nat version
  FieldEncoding.narrow.putModulus modulus
  if version ≥ 3 then
    u8 (if bc.noMemoize then 1 else 0)
  list bc.functions fun fn => do
    str fn.name
    list fn.params putMutTy
    putMutTy fn.result
    nat fn.registers
    array fn.code (putMutInstruction encode)
    if version ≥ 3 then
      u8 (mutFunctionFlags fn)
  list bc.enums fun decl => do
    str decl.name
    list decl.constructors fun c => do
      str c.name
      list c.fields putMutTy
  list bc.tables fun table => do
    str table.name
    putMutTy table.type
    list table.rows fun row => nats (row.map encode)
  list bc.maps fun map => do
    str map.name
    list map.params putMutTy
    putMutTy map.result
    nat map.input
    nat map.output
  list entries fun entry => do
    str entry.name
    nat entry.function
    list entry.inputs putIOType
    option entry.output putIOType

/-- Write a complete `.ixa` package (`"IXAIURP\0"`, format version 2, pooled `program`,
optional `trace` section), matching `aiur::artifact::Package::encode`. -/
def putMutPackage (bc : MutBytecode F) (modulus : Nat) (encode : F → Nat)
    (trace : Option ByteArray := none) : PutM Unit := do
  raw Aiur.Artifact.packageMagic
  nat Aiur.Artifact.formatVersion
  putProgramSection bc modulus encode
  option trace raw

/-- Encode a complete `.ixa` package decodable by `aiur::artifact::Package::decode`. -/
def encodeProgramBytes (bc : MutBytecode F) (modulus : Nat) (encode : F → Nat)
    (trace : Option ByteArray := none) : Except String ByteArray :=
  Ixon.run (putMutPackage bc modulus encode trace)

/-- Encode only the pooled `program` section (without the `IXAIURP\0` envelope). -/
def encodeProgramSection (bc : MutBytecode F) (modulus : Nat) (encode : F → Nat) :
    Except String ByteArray :=
  Ixon.run (putProgramSection bc modulus encode)

/-- Encode the inline-row `program` bytes matching `aiur::artifact::program_bytes`. -/
def encodeProgramInline (bc : MutBytecode F) (modulus : Nat) (encode : F → Nat) :
    Except String ByteArray :=
  Ixon.run (putProgramInline bc modulus encode)

/-! ### JSON Encoding (matching `crates/aiur/src/bytecode.rs` & `value.rs`) -/

private def natArrayJson (xs : List Nat) : Json :=
  Json.arr (xs.map Json.num).toArray

/-- JSON encoding of `MutTy` matching `aiur::bytecode::Type` (`#[serde(tag = "kind", rename_all = "snake_case")]`). -/
def mutTyToJson : MutTy → Json
  | .field => Json.mkObj [("kind", Json.str "field")]
  | .tuple items =>
      Json.mkObj [
        ("kind", Json.str "tuple"),
        ("items", Json.arr (items.attach.map fun ⟨t, _⟩ => mutTyToJson t).toArray)
      ]
  | .ptr target =>
      Json.mkObj [("kind", Json.str "ptr"), ("target", mutTyToJson target)]
  | .mutPtr target =>
      Json.mkObj [("kind", Json.str "mut_ptr"), ("target", mutTyToJson target)]
  | .mutSlice target =>
      Json.mkObj [("kind", Json.str "mut_slice"), ("target", mutTyToJson target)]
  | .enum name =>
      Json.mkObj [("kind", Json.str "enum"), ("name", Json.str name)]
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- JSON encoding of `IOType` matching `aiur::value::IoType` (`#[serde(tag = "kind", rename_all = "snake_case")]`). -/
def ioTypeToJson : IOType → Json
  | .field => Json.mkObj [("kind", Json.str "field")]
  | .tuple items =>
      Json.mkObj [
        ("kind", Json.str "tuple"),
        ("items", Json.arr (items.attach.map fun ⟨t, _⟩ => ioTypeToJson t).toArray)
      ]
  | .array element length =>
      Json.mkObj [
        ("kind", Json.str "array"),
        ("element", ioTypeToJson element),
        ("length", Json.num length)
      ]
  | .record name fields =>
      Json.mkObj [
        ("kind", Json.str "struct"),
        ("name", Json.str name),
        ("fields", Json.arr (fields.attach.map fun ⟨(n, t), _⟩ =>
          Json.arr #[Json.str n, ioTypeToJson t]).toArray)
      ]
  | .enum name constructors =>
      Json.mkObj [
        ("kind", Json.str "enum"),
        ("name", Json.str name),
        ("constructors", Json.arr (constructors.attach.map fun ⟨(n, fs), _⟩ =>
          Json.arr #[Json.str n, Json.arr (fs.attach.map fun ⟨t, _⟩ => ioTypeToJson t).toArray]).toArray)
      ]
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  · have := List.sizeOf_lt_of_mem ‹_›; omega
  · omega
  · have h := List.sizeOf_lt_of_mem ‹_›; simp at h; omega
  · have h₁ := List.sizeOf_lt_of_mem ‹(n, fs) ∈ constructors›
    have h₂ := List.sizeOf_lt_of_mem ‹t ∈ fs›
    simp at *; omega

def binOpToJson : Aiur.BinOp → Json
  | .add => Json.str "add"
  | .sub => Json.str "sub"
  | .mul => Json.str "mul"
  | .div => Json.str "div"

private def testsToJson (encode : F → Nat) (tests : List (MutRegister × F)) : Json :=
  Json.arr (tests.map fun (r, v) => Json.arr #[Json.num r, Json.num (encode v)]).toArray

/-- JSON encoding of `MutInstruction` matching `aiur::bytecode::Instruction<u64>`
(`#[serde(tag = "op", rename_all = "snake_case")]`). -/
def mutInstructionToJson (encode : F → Nat) : MutInstruction F → Json
  | .literal dest value =>
      Json.mkObj [
        ("op", Json.str "literal"),
        ("dest", Json.num dest),
        ("value", Json.num (encode value))
      ]
  | .copy dest source =>
      Json.mkObj [
        ("op", Json.str "copy"),
        ("dest", natArrayJson dest),
        ("source", natArrayJson source)
      ]
  | .neg dest source =>
      Json.mkObj [
        ("op", Json.str "neg"),
        ("dest", Json.num dest),
        ("source", Json.num source)
      ]
  | .binary dest op left right =>
      Json.mkObj [
        ("op", Json.str "binary"),
        ("dest", Json.num dest),
        ("operator", binOpToJson op),
        ("left", Json.num left),
        ("right", Json.num right)
      ]
  | .guard tests message =>
      Json.mkObj [
        ("op", Json.str "guard"),
        ("tests", testsToJson encode tests),
        ("message", Json.str message)
      ]
  | .branch tests otherwise =>
      Json.mkObj [
        ("op", Json.str "branch"),
        ("tests", testsToJson encode tests),
        ("otherwise", Json.num otherwise)
      ]
  | .jump target =>
      Json.mkObj [
        ("op", Json.str "jump"),
        ("target", Json.num target)
      ]
  | .call function args dest =>
      Json.mkObj [
        ("op", Json.str "call"),
        ("function", Json.num function),
        ("args", natArrayJson args),
        ("dest", natArrayJson dest)
      ]
  | .store type value dest =>
      Json.mkObj [
        ("op", Json.str "store"),
        ("type", mutTyToJson type),
        ("value", natArrayJson value),
        ("dest", Json.num dest)
      ]
  | .load type pointer dest =>
      Json.mkObj [
        ("op", Json.str "load"),
        ("type", mutTyToJson type),
        ("pointer", Json.num pointer),
        ("dest", natArrayJson dest)
      ]
  | .hint type keyType key dest channel =>
      Json.mkObj [
        ("op", Json.str "hint"),
        ("channel", Json.str channel),
        ("type", mutTyToJson type),
        ("key_type", mutTyToJson keyType),
        ("key", natArrayJson key),
        ("dest", natArrayJson dest)
      ]
  | .assertEq left right assertion =>
      Json.mkObj [
        ("op", Json.str "assert_eq"),
        ("left", natArrayJson left),
        ("right", natArrayJson right),
        ("message", match assertion.message with | none => Json.null | some m => Json.str m),
        ("runtime_check", Json.bool assertion.runtimeCheck)
      ]
  | .ret value =>
      Json.mkObj [
        ("op", Json.str "ret"),
        ("value", natArrayJson value)
      ]
  | .fail message =>
      Json.mkObj [
        ("op", Json.str "fail"),
        ("message", Json.str message)
      ]
  | .ptrEq dest left right =>
      Json.mkObj [
        ("op", Json.str "ptr_eq"),
        ("dest", Json.num dest),
        ("left", Json.num left),
        ("right", Json.num right)
      ]
  | .alloc type values dest =>
      Json.mkObj [
        ("op", Json.str "alloc"),
        ("type", mutTyToJson type),
        ("values", natArrayJson values),
        ("dest", Json.num dest)
      ]
  | .read type pointer dest =>
      Json.mkObj [
        ("op", Json.str "read"),
        ("type", mutTyToJson type),
        ("pointer", Json.num pointer),
        ("dest", natArrayJson dest)
      ]
  | .write type pointer values =>
      Json.mkObj [
        ("op", Json.str "write"),
        ("type", mutTyToJson type),
        ("pointer", Json.num pointer),
        ("values", natArrayJson values)
      ]
  | .mutPtrEq dest left right =>
      Json.mkObj [
        ("op", Json.str "mut_ptr_eq"),
        ("dest", Json.num dest),
        ("left", Json.num left),
        ("right", Json.num right)
      ]
  | .allocSlice type init len dest =>
      Json.mkObj [
        ("op", Json.str "alloc_slice"),
        ("type", mutTyToJson type),
        ("init", natArrayJson init),
        ("len", Json.num len),
        ("dest", natArrayJson dest)
      ]
  | .sliceLen type slice dest =>
      Json.mkObj [
        ("op", Json.str "slice_len"),
        ("type", mutTyToJson type),
        ("slice", natArrayJson slice),
        ("dest", Json.num dest)
      ]
  | .sliceRead type slice index dest =>
      Json.mkObj [
        ("op", Json.str "slice_read"),
        ("type", mutTyToJson type),
        ("slice", natArrayJson slice),
        ("index", Json.num index),
        ("dest", natArrayJson dest)
      ]
  | .sliceWrite type slice index values =>
      Json.mkObj [
        ("op", Json.str "slice_write"),
        ("type", mutTyToJson type),
        ("slice", natArrayJson slice),
        ("index", Json.num index),
        ("values", natArrayJson values)
      ]
  | .sliceSub type slice start len dest =>
      Json.mkObj [
        ("op", Json.str "slice_sub"),
        ("type", mutTyToJson type),
        ("slice", natArrayJson slice),
        ("start", Json.num start),
        ("len", Json.num len),
        ("dest", natArrayJson dest)
      ]

def mutFunctionToJson (encode : F → Nat) (fn : MutBytecodeFunction F) : Json :=
  let fields := [
    ("name", Json.str fn.name),
    ("params", Json.arr (fn.params.map mutTyToJson).toArray),
    ("result", mutTyToJson fn.result),
    ("registers", Json.num fn.registers),
    ("code", Json.arr (fn.code.map (mutInstructionToJson encode)))
  ]
  let fields := if fn.isMutable then fields ++ [("is_mutable", Json.bool true)] else fields
  Json.mkObj fields

def mutEnumToJson (decl : MutEnumDecl) : Json :=
  Json.mkObj [
    ("name", Json.str decl.name),
    ("constructors", Json.arr (decl.constructors.map fun c =>
      Json.mkObj [
        ("name", Json.str c.name),
        ("fields", Json.arr (c.fields.map mutTyToJson).toArray)
      ]).toArray)
  ]

def mutTableToJson (encode : F → Nat) (table : MutBytecodeTable F) : Json :=
  Json.mkObj [
    ("name", Json.str table.name),
    ("type", mutTyToJson table.type),
    ("rows", Json.arr (table.rows.map fun r => natArrayJson (r.map encode)).toArray)
  ]

def mutMapToJson (map : MutBytecodeMap) : Json :=
  Json.mkObj [
    ("name", Json.str map.name),
    ("params", Json.arr (map.params.map mutTyToJson).toArray),
    ("result", mutTyToJson map.result),
    ("input", Json.num map.input),
    ("output", Json.num map.output)
  ]

def mutEntryToJson (entry : MutEntryInterface) : Json :=
  Json.mkObj [
    ("name", Json.str entry.name),
    ("function", Json.num entry.function),
    ("inputs", Json.arr (entry.inputs.map ioTypeToJson).toArray),
    ("output", match entry.output with | none => Json.null | some o => ioTypeToJson o)
  ]

/-- Encode a `MutBytecode` program as `Lean.Json` matching `serde_json::from_str::<aiur::Program<u64>>`. -/
def toJson (bc : MutBytecode F) (modulus : Nat) (encode : F → Nat) : Except String Json := do
  if modulus < 2 || modulus ≥ 2 ^ 64 then
    throw "execution requires a prime modulus fitting UInt64"
  let entries ← resolveEntries bc
  let header := [
    ("version", Json.num (mutBytecodeVersion bc)),
    ("modulus", Json.num modulus)
  ]
  let header := if bc.noMemoize then header ++ [("no_memoize", Json.bool true)] else header
  return Json.mkObj (header ++ [
    ("functions", Json.arr (bc.functions.map (mutFunctionToJson encode)).toArray),
    ("enums", Json.arr (bc.enums.map mutEnumToJson).toArray),
    ("tables", Json.arr (bc.tables.map (mutTableToJson encode)).toArray),
    ("maps", Json.arr (bc.maps.map mutMapToJson).toArray),
    ("entries", Json.arr (entries.map mutEntryToJson).toArray)
  ])

/-- Compact JSON string matching `serde_json::from_str::<aiur::Program<u64>>`. -/
def toJsonString (bc : MutBytecode F) (modulus : Nat) (encode : F → Nat) : Except String String :=
  (toJson bc modulus encode).map Json.compress

/-! ### Wire-Format Sanity Theorems & Examples -/

theorem mutBytecodeVersion_eq_three_iff (bc : MutBytecode F) :
    mutBytecodeVersion bc = 3 ↔ bc.needsV3 = true := by
  unfold mutBytecodeVersion
  cases bc.needsV3 <;> simp

theorem mutBytecodeVersion_eq_two_iff (bc : MutBytecode F) :
    mutBytecodeVersion bc = 2 ↔ bc.needsV3 = false := by
  unfold mutBytecodeVersion
  cases bc.needsV3 <;> simp

theorem mutFunctionFlags_lt_two (fn : MutBytecodeFunction F) :
    (mutFunctionFlags fn).toNat < 2 := by
  unfold mutFunctionFlags
  cases fn.isMutable <;> decide

theorem mutFunctionFlags_cases (fn : MutBytecodeFunction F) :
    (fn.isMutable = false → mutFunctionFlags fn = 0) ∧
    (fn.isMutable = true → mutFunctionFlags fn = 1) := by
  unfold mutFunctionFlags
  cases fn.isMutable <;> simp

/-- `mutPtr` uses binary type tag `4`, matching `crates/aiur/src/artifact.rs`. -/
theorem putMutTy_mutPtr_field :
    Ixon.run (putMutTy (.mutPtr .field)) = .ok ⟨#[4, 0]⟩ := by
  rw [putMutTy.eq_5, putMutTy.eq_1]
  rfl

/-- `mutSlice` uses binary type tag `5`, matching `crates/aiur/src/artifact.rs`. -/
theorem putMutTy_mutSlice_field :
    Ixon.run (putMutTy (.mutSlice .field)) = .ok ⟨#[5, 0]⟩ := by
  rw [putMutTy.eq_6, putMutTy.eq_1]
  rfl

/-- `alloc`, `read`, `write`, and `mutPtrEq` use opcodes `15..18`, matching `crates/aiur/src/artifact.rs`. -/
theorem putMutInstruction_alloc_field :
    Ixon.run (putMutInstruction (F := Nat) id (.alloc .field [0] 1)) = .ok ⟨#[15, 0, 1, 0, 1]⟩ := by
  simp only [putMutInstruction, putMutInstructionWith, putMutTy.eq_1]
  rfl

theorem putMutInstruction_read_field :
    Ixon.run (putMutInstruction (F := Nat) id (.read .field 1 [2])) = .ok ⟨#[16, 0, 1, 1, 2]⟩ := by
  simp only [putMutInstruction, putMutInstructionWith, putMutTy.eq_1]
  rfl

theorem putMutInstruction_write_field :
    Ixon.run (putMutInstruction (F := Nat) id (.write .field 1 [2])) = .ok ⟨#[17, 0, 1, 1, 2]⟩ := by
  simp only [putMutInstruction, putMutInstructionWith, putMutTy.eq_1]
  rfl

theorem putMutInstruction_mutPtrEq :
    Ixon.run (putMutInstruction (F := Nat) id (.mutPtrEq 3 1 2)) = .ok ⟨#[18, 3, 1, 2]⟩ := rfl

/-- `allocSlice`, `sliceLen`, `sliceRead`, `sliceWrite`, and `sliceSub` use opcodes `19..23`. -/
theorem putMutInstruction_allocSlice_field :
    Ixon.run (putMutInstruction (F := Nat) id (.allocSlice .field [0] 1 [2, 3])) =
      .ok ⟨#[19, 0, 1, 0, 1, 2, 2, 3]⟩ := by
  simp only [putMutInstruction, putMutInstructionWith, putMutTy.eq_1]
  rfl

theorem putMutInstruction_sliceLen_field :
    Ixon.run (putMutInstruction (F := Nat) id (.sliceLen .field [2, 3] 4)) =
      .ok ⟨#[20, 0, 2, 2, 3, 4]⟩ := by
  simp only [putMutInstruction, putMutInstructionWith, putMutTy.eq_1]
  rfl

theorem putMutInstruction_sliceRead_field :
    Ixon.run (putMutInstruction (F := Nat) id (.sliceRead .field [2, 3] 4 [5])) =
      .ok ⟨#[21, 0, 2, 2, 3, 4, 1, 5]⟩ := by
  simp only [putMutInstruction, putMutInstructionWith, putMutTy.eq_1]
  rfl

theorem putMutInstruction_sliceWrite_field :
    Ixon.run (putMutInstruction (F := Nat) id (.sliceWrite .field [2, 3] 4 [5])) =
      .ok ⟨#[22, 0, 2, 2, 3, 4, 1, 5]⟩ := by
  simp only [putMutInstruction, putMutInstructionWith, putMutTy.eq_1]
  rfl

theorem putMutInstruction_sliceSub_field :
    Ixon.run (putMutInstruction (F := Nat) id (.sliceSub .field [2, 3] 4 5 [6, 7])) =
      .ok ⟨#[23, 0, 2, 2, 3, 4, 5, 2, 6, 7]⟩ := by
  simp only [putMutInstruction, putMutInstructionWith, putMutTy.eq_1]
  rfl

/-- Nested tuples of enums resolve to `IOType` at depth `decls.length + 1`, while
mutable pointers and slices return `none`. -/
example :
    let decls : MutDeclarations :=
      [{ name := "Step", constructors := [{ name := "Inc", fields := [] }, { name := "Add", fields := [.field] }] }]
    ioTypeOfMutTy decls (decls.length + 1) (.tuple [.field, .tuple [.enum "Step"]]) =
      some (.tuple [.field, .tuple [.enum "Step" [("Inc", []), ("Add", [.field])]]]) := by
  simp [ioTypeOfMutTy, ioTypeOfMutTyWith, MutDeclarations.findEnum?]

example :
    ioTypeOfMutTy [] 1 (.mutPtr .field) = none := by
  simp [ioTypeOfMutTy, ioTypeOfMutTyWith]

example :
    ioTypeOfMutTy [] 1 (.mutSlice .field) = none := by
  simp [ioTypeOfMutTy, ioTypeOfMutTyWith]

example :
    mutTyToJson (.mutPtr .field) =
      Json.mkObj [("kind", Json.str "mut_ptr"), ("target", Json.mkObj [("kind", Json.str "field")])] := by
  simp [mutTyToJson]

example :
    mutTyToJson (.mutSlice .field) =
      Json.mkObj [("kind", Json.str "mut_slice"), ("target", Json.mkObj [("kind", Json.str "field")])] := by
  simp [mutTyToJson]

example :
    mutInstructionToJson (F := Nat) id (.alloc .field [0] 1) =
      Json.mkObj [
        ("op", Json.str "alloc"),
        ("type", Json.mkObj [("kind", Json.str "field")]),
        ("values", Json.arr #[Json.num 0]),
        ("dest", Json.num 1)
      ] := by
  simp [mutInstructionToJson, mutTyToJson, natArrayJson]; rfl

example :
    mutInstructionToJson (F := Nat) id (.read .field 1 [2]) =
      Json.mkObj [
        ("op", Json.str "read"),
        ("type", Json.mkObj [("kind", Json.str "field")]),
        ("pointer", Json.num 1),
        ("dest", Json.arr #[Json.num 2])
      ] := by
  simp [mutInstructionToJson, mutTyToJson, natArrayJson]; rfl

example :
    mutInstructionToJson (F := Nat) id (.write .field 1 [2]) =
      Json.mkObj [
        ("op", Json.str "write"),
        ("type", Json.mkObj [("kind", Json.str "field")]),
        ("pointer", Json.num 1),
        ("values", Json.arr #[Json.num 2])
      ] := by
  simp [mutInstructionToJson, mutTyToJson, natArrayJson]; rfl

example :
    mutInstructionToJson (F := Nat) id (.mutPtrEq 3 1 2) =
      Json.mkObj [
        ("op", Json.str "mut_ptr_eq"),
        ("dest", Json.num 3),
        ("left", Json.num 1),
        ("right", Json.num 2)
      ] := by
  simp [mutInstructionToJson]; rfl

example :
    mutInstructionToJson (F := Nat) id (.allocSlice .field [0] 1 [2, 3]) =
      Json.mkObj [
        ("op", Json.str "alloc_slice"),
        ("type", Json.mkObj [("kind", Json.str "field")]),
        ("init", Json.arr #[Json.num 0]),
        ("len", Json.num 1),
        ("dest", Json.arr #[Json.num 2, Json.num 3])
      ] := by
  simp [mutInstructionToJson, mutTyToJson, natArrayJson]; rfl

example :
    mutInstructionToJson (F := Nat) id (.sliceLen .field [2, 3] 4) =
      Json.mkObj [
        ("op", Json.str "slice_len"),
        ("type", Json.mkObj [("kind", Json.str "field")]),
        ("slice", Json.arr #[Json.num 2, Json.num 3]),
        ("dest", Json.num 4)
      ] := by
  simp [mutInstructionToJson, mutTyToJson, natArrayJson]; rfl

example :
    mutInstructionToJson (F := Nat) id (.sliceRead .field [2, 3] 4 [5]) =
      Json.mkObj [
        ("op", Json.str "slice_read"),
        ("type", Json.mkObj [("kind", Json.str "field")]),
        ("slice", Json.arr #[Json.num 2, Json.num 3]),
        ("index", Json.num 4),
        ("dest", Json.arr #[Json.num 5])
      ] := by
  simp [mutInstructionToJson, mutTyToJson, natArrayJson]; rfl

example :
    mutInstructionToJson (F := Nat) id (.sliceWrite .field [2, 3] 4 [5]) =
      Json.mkObj [
        ("op", Json.str "slice_write"),
        ("type", Json.mkObj [("kind", Json.str "field")]),
        ("slice", Json.arr #[Json.num 2, Json.num 3]),
        ("index", Json.num 4),
        ("values", Json.arr #[Json.num 5])
      ] := by
  simp [mutInstructionToJson, mutTyToJson, natArrayJson]; rfl

example :
    mutInstructionToJson (F := Nat) id (.sliceSub .field [2, 3] 4 5 [6, 7]) =
      Json.mkObj [
        ("op", Json.str "slice_sub"),
        ("type", Json.mkObj [("kind", Json.str "field")]),
        ("slice", Json.arr #[Json.num 2, Json.num 3]),
        ("start", Json.num 4),
        ("len", Json.num 5),
        ("dest", Json.arr #[Json.num 6, Json.num 7])
      ] := by
  simp [mutInstructionToJson, mutTyToJson, natArrayJson]; rfl

example :
    let fn : MutBytecodeFunction Nat :=
      { name := "f", params := [.field], result := .field, registers := 1,
        code := #[.ret [0]], isMutable := false }
    let bc : MutBytecode Nat :=
      { functions := [fn], enums := [], tables := [], maps := [],
        entries := [("f", 0)], noMemoize := true }
    toJson bc 17 id =
    .ok (Json.mkObj [
      ("version", Json.num 3),
      ("modulus", Json.num 17),
      ("no_memoize", Json.bool true),
      ("functions", Json.arr #[Json.mkObj [
        ("name", Json.str "f"),
        ("params", Json.arr #[Json.mkObj [("kind", Json.str "field")]]),
        ("result", Json.mkObj [("kind", Json.str "field")]),
        ("registers", Json.num 1),
        ("code", Json.arr #[Json.mkObj [("op", Json.str "ret"), ("value", Json.arr #[Json.num 0])]])
      ]]),
      ("enums", Json.arr #[]),
      ("tables", Json.arr #[]),
      ("maps", Json.arr #[]),
      ("entries", Json.arr #[Json.mkObj [
        ("name", Json.str "f"),
        ("function", Json.num 0),
        ("inputs", Json.arr #[Json.mkObj [("kind", Json.str "field")]]),
        ("output", Json.mkObj [("kind", Json.str "field")])
      ]])
    ]) := by
  simp [toJson, resolveEntries, callableSignature?, ioTypeOfMutTy, ioTypeOfMutTyWith,
    mutBytecodeVersion, MutBytecode.needsV3, MutBytecode.hasMutableFunctions,
    MutBytecode.hasSliceOpsOrTypes, mutFunctionToJson, mutTyToJson, mutInstructionToJson,
    mutEntryToJson, ioTypeToJson, natArrayJson]
  rfl

/-- Binary v3 program header places global `no_memoize` byte immediately after `modulus`
(while v2 pure slice-free memoized programs omit the flag byte). -/
theorem encodeProgramInline_v3_noMemoize_layout :
    let bc : MutBytecode Nat :=
      { functions := [], enums := [], tables := [], maps := [],
        entries := [], noMemoize := true }
    encodeProgramInline bc 17 id = .ok ⟨#[3, 17, 1, 0, 0, 0, 0, 0]⟩ := by
  rfl

theorem encodeProgramInline_v2_memoized_layout :
    let bc : MutBytecode Nat :=
      { functions := [], enums := [], tables := [], maps := [],
        entries := [], noMemoize := false }
    encodeProgramInline bc 17 id = .ok ⟨#[2, 17, 0, 0, 0, 0, 0]⟩ := by
  rfl

theorem getMutTy_mutSlice_field :
    Ixon.decode getMutTy ⟨#[5, 0]⟩ = .ok (.mutSlice .field) := by
  rfl

end Aiur.Mutable

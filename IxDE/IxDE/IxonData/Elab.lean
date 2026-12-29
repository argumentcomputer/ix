import IxDE.IxonData.Schema
import Ix.Frontend.Parser.Term

/-!
# `IxDE.IxonData.Elab` — Pure-Data `.ixon` Parser & Bidirectional Schema Elaborator

Built directly on `Ix.Frontend.Parser.Term.parseTerm` (zero JSON, zero `IO`,
zero `partial`, standard axioms only):
- Optional `schema TypeName` header.
- Strict fail-closed pure-data syntax gate rejecting `IO`, `unsafe`, `partial`,
  `sorry`, `admit`, `by`/tactics, `calc`, macros, lambdas, holes, and unknown fields.
- Schema-directed bidirectional expected-type inference supporting:
  * `{ field := val, ... }` and `{ base with field := val, ... }`
  * Omitted structure fields filled deterministically from Lean `structure` defaults
  * `.ctor` dot-shorthand (nullary enums & payload constructors, incl. `.ctor { ... }`)
  * `[a, b]` (`List`) and `#[a, b]` (`Array` / `ByteArray`)
  * `⟨a, b⟩` (anonymous constructor for `Prod`, `structure`, or single-ctor `inductive`)
  * `#<128-hex>` `64 B` `B2M16` `Address` literals (rejecting 64-hex legacy BLAKE3 & malformed `#`)
  * `Nat`, `Int` (incl. unary `-`), `Bool`, `String`, `ByteArray` (`ByteArray.mk`, `ByteArray.ofHex`, `ByteArray.empty`)
  * Local `let x := v; body` and `let x : T := v; body` bindings (unfolded canonically)
-/

set_option autoImplicit false

namespace IxDE.IxonData

open Ix.Frontend
open Ix.Frontend.Parser

/-! ## Section 1: Pure Lexical Pre-Scan (`schema` Header & Fail-Closed Keyword / `#hash` Gate) -/

private def isSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.'

private def isLowerHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isAnyHex (c : Char) : Bool :=
  isLowerHex c || ('A' ≤ c && c ≤ 'F')

/-- Skip whitespace, `--` line comments, and nested `/- ... -/` block comments. -/
private def skipWsAndComments : Nat → List Char → Option (List Char)
  | 0, cs => some cs
  | fuel + 1, cs =>
    match cs with
    | [] => some []
    | c :: rest =>
      if isSpaceChar c then
        skipWsAndComments fuel rest
      else if c == '-' then
        match rest with
        | '-' :: rest2 =>
          skipWsAndComments fuel (dropToNewline rest2)
        | _ => some cs
      else if c == '/' then
        match rest with
        | '-' :: rest2 =>
          match skipBlockComment fuel 1 rest2 with
          | some after => skipWsAndComments fuel after
          | none => none
        | _ => some cs
      else some cs
where
  dropToNewline : List Char → List Char
    | [] => []
    | '\n' :: rs => rs
    | _ :: rs => dropToNewline rs
  skipBlockComment : Nat → Nat → List Char → Option (List Char)
    | _, 0, rs => some rs
    | 0, _, _ => none
    | _ + 1, depth, [] => if depth == 0 then some [] else none
    | fuel + 1, depth, '/' :: '-' :: rs => skipBlockComment fuel (depth + 1) rs
    | fuel + 1, depth, '-' :: '/' :: rs => skipBlockComment fuel (depth - 1) rs
    | fuel + 1, depth, _ :: rs => skipBlockComment fuel depth rs

private def takeWord : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if isIdentCont c then
      let (w, rest) := takeWord cs
      (c :: w, rest)
    else ([], c :: cs)

private def skipStringChars : Nat → List Char → Option (List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, '\\' :: _ :: rs => skipStringChars fuel rs
  | _ + 1, '"' :: rs => some rs
  | fuel + 1, _ :: rs => skipStringChars fuel rs

/-- Forbidden non-pure-data top-level or embedded keywords. -/
private def forbiddenKeywords : List String :=
  ["unsafe", "partial", "sorry", "admit", "sorryAx", "by", "calc",
   "macro", "macro_rules", "syntax", "elab", "elab_rules", "do",
   "axiom", "opaque", "def", "theorem", "inductive", "structure", "class"]

/-- Forbidden root namespaces / effectful monads. -/
private def forbiddenRoots : List String :=
  ["IO", "BaseIO", "EIO", "ST", "EST", "Lean", "MetaM", "CoreM", "TermElabM",
   "CommandElabM", "TacticM", "Bind", "Pure", "unsafe", "partial", "sorry",
   "admit", "sorryAx", "macro", "elab", "syntax"]

/-- Scan source outside strings & comments to catch malformed `#hash` literals
(anything `#...` other than `#[` array literal that is not an exact 128-char
lowercase hex `B2M16` digest) and forbidden keywords cleanly fail-closed! -/
private def preScanSource (src : String) : Except IxonDataError Unit :=
  go (src.length + 16) src.toList
where
  go : Nat → List Char → Except IxonDataError Unit
    | 0, _ => .ok ()
    | _ + 1, [] => .ok ()
    | fuel + 1, cs =>
      match skipWsAndComments (fuel + 1) cs with
      | none => .error (.parseError "unterminated block comment")
      | some [] => .ok ()
      | some ('"' :: rest) =>
        match skipStringChars (fuel + 1) rest with
        | some after => go fuel after
        | none => .error (.parseError "unterminated string literal")
      | some ('#' :: '[' :: rest) =>
        go fuel rest
      | some ('#' :: rest) =>
        -- Collect all contiguous ident/hex chars after `#`
        let rec takeHashTok : List Char → List Char × List Char
          | [] => ([], [])
          | c :: rs =>
            if c.isAlphanum || c == '_' then
              let (h, r) := takeHashTok rs
              (c :: h, r)
            else ([], c :: rs)
        let (tok, after) := takeHashTok rest
        let raw := "#" ++ String.ofList tok
        if tok.isEmpty then
          .error (.malformedHash raw "empty `#` reference (expected 128 lowercase hex digits)")
        else if tok.any (fun c => 'A' ≤ c && c ≤ 'F') then
          .error (.malformedHash raw "uppercase hex digits are forbidden (B2M16 addresses must be lowercase)")
        else if !tok.all isLowerHex then
          .error (.malformedHash raw "invalid non-hex character in B2M16 address literal")
        else if tok.length != 128 then
          .error (.malformedHash raw s!"B2M16 address must be exactly 128 hex digits, got {tok.length}")
        else
          go fuel after
      | some (c :: rest) =>
        if isIdentStart c then
          let (wChars, after) := takeWord (c :: rest)
          let word := String.ofList wChars
          if forbiddenKeywords.contains word then
            .error (.forbiddenConstruct word "non-pure-data keyword rejected in .ixon data profile")
          else
            let rootSeg := (word.splitOn ".").headD word
            if forbiddenRoots.contains rootSeg then
              .error (.forbiddenConstruct rootSeg s!"forbidden effectful/meta identifier `{word}`")
            else
              go fuel after
        else
          go fuel rest

/-- Extract optional leading `schema TypeName` header from `.ixon` data source. -/
def splitSchemaHeader (src : String) : Except IxonDataError (Option String × String) := do
  let cs := src.toList
  let some cs1 := skipWsAndComments (cs.length + 16) cs
    | throw (.parseError "unterminated block comment")
  match cs1 with
  | [] => throw (.parseError "empty .ixon data input")
  | c :: _ =>
    if isIdentStart c then
      let (wChars, rest1) := takeWord cs1
      let word := String.ofList wChars
      if word == "schema" then
        -- Must be followed by whitespace
        match rest1 with
        | sp :: _ =>
          if isSpaceChar sp then
            let some rest2 := skipWsAndComments (rest1.length + 16) rest1
              | throw (.parseError "unterminated block comment after `schema`")
            match rest2 with
            | nc :: _ =>
              if isIdentStart nc then
                let (tyChars, rest3) := takeWord rest2
                let tyName := String.ofList tyChars
                let rest4 := match skipWsAndComments (rest3.length + 16) rest3 with
                  | some (';' :: r) => r
                  | some r => r
                  | none => rest3
                return (some tyName, String.ofList rest4)
              else
                throw (.parseError "expected schema type name after `schema`")
            | [] => throw (.parseError "expected schema type name after `schema`")
          else
            return (none, src)
        | [] => throw (.parseError "expected schema type name after `schema`")
      else
        return (none, src)
    else
      return (none, src)

/-! ## Section 2: AST-Level Fail-Closed Pure-Data Validation Over `Ix.Frontend.Stx` -/

/-- Reject any non-pure-data `Ix.Frontend.Stx` node fail-closed before elaboration. -/
def validatePureDataStx : Nat → Stx → Except IxonDataError Unit
  | 0, _ => .error .fuelExhausted
  | fuel + 1, stx =>
    match stx with
    | .missing => .error (.parseError "missing syntax node")
    | .snil => .ok ()
    | .scons h t => do
      validatePureDataStx fuel h
      validatePureDataStx fuel t
    | .atom _ _ => .ok ()
    | .ident _ _ fn =>
      let full := Name.toStringTotal (FName.toIxName fn)
      let rootSeg := (full.splitOn ".").headD full
      if forbiddenKeywords.contains full || forbiddenRoots.contains rootSeg then
        .error (.forbiddenConstruct rootSeg s!"forbidden identifier `{full}`")
      else
        .ok ()
    | .node _ kind args =>
      if kind == SyntaxKindF.sorryTerm then
        .error (.forbiddenConstruct "sorry" "`sorry` is forbidden in pure-data .ixon")
      else if kind == SyntaxKindF.byTactic || kind == SyntaxKindF.calcTerm then
        .error (.forbiddenConstruct "by/tactic" "tactic proofs (`by`/`calc`) are forbidden in pure-data .ixon")
      else if kind == SyntaxKindF.macroCall || kind == SyntaxKindF.antiquotTerm then
        .error (.forbiddenConstruct "macro" "macros and antiquotations are forbidden in pure-data .ixon")
      else if kind == SyntaxKindF.funTerm then
        .error (.forbiddenConstruct "fun" "lambdas are forbidden in pure-data .ixon")
      else if kind == SyntaxKindF.forallTerm || kind == SyntaxKindF.arrowTerm then
        .error (.forbiddenConstruct "forall/arrow" "function/Pi types are forbidden in pure-data terms")
      else if kind == SyntaxKindF.letRecTerm || kind == SyntaxKindF.letBorrowTerm then
        .error (.forbiddenConstruct "let rec/borrow" "recursive/borrowed lets are forbidden in pure-data .ixon")
      else if kind == SyntaxKindF.matchTerm || kind == SyntaxKindF.ifTerm then
        .error (.forbiddenConstruct "control-flow" "`match`/`if` expressions are forbidden in pure-data .ixon")
      else if kind == SyntaxKindF.sortTerm || kind == SyntaxKindF.propTerm || kind == SyntaxKindF.typeTerm then
        .error (.forbiddenConstruct "Sort/Type/Prop" "universe terms are forbidden in pure-data values")
      else if kind == SyntaxKindF.holeTerm then
        .error (.forbiddenConstruct "_" "placeholder holes `_` are forbidden in pure-data .ixon")
      else if kind == SyntaxKindF.projTerm then
        -- Allow `.ctor` (whose arg0 is synthetic `holeTerm "_"`) and `x.field`, validate children carefully
        let c0 := Syntax.getArg stx 0
        let c2 := Syntax.getArg stx 2
        if Syntax.isOfKindF c0 SyntaxKindF.holeTerm then
          validatePureDataStx fuel c2
        else do
          validatePureDataStx fuel c0
          validatePureDataStx fuel c2
      else if kind == SyntaxKindF.typeAscription then
        -- `(e : T)`: validate `e` strictly (type `T` is parsed by `parseTypeStx`)
        validatePureDataStx fuel (Syntax.getArg stx 1)
      else if kind == SyntaxKindF.letTerm then
        -- `let x (: T)? := rhs; body`: validate rhs & body (type T parsed by `parseTypeStx`)
        let binders := Syntax.getArgs (Syntax.getArg stx 3)
        if !binders.isEmpty then
          .error (.forbiddenConstruct "let-fn" "parameterized `let` functions are forbidden in pure-data .ixon")
        else do
          validatePureDataStx fuel (Syntax.getArg stx 6)
          validatePureDataStx fuel (Syntax.getArg stx 8)
      else
        validatePureDataStx fuel args

/-! ## Section 3: Bidirectional Schema-Directed Elaboration -/

/-- Flatten a left-associated `appTerm` spine into `(head, args)` in left-to-right order. -/
private def unfoldAppAux : Nat → Stx → List Stx → Stx × List Stx
  | 0, s, acc => (s, acc)
  | fuel + 1, stx, acc =>
    if Syntax.isOfKindF stx SyntaxKindF.appTerm then
      unfoldAppAux fuel (Syntax.getArg stx 0) (Syntax.getArg stx 1 :: acc)
    else
      (stx, acc)

private def unfoldApp (stx : Stx) : Stx × List Stx :=
  unfoldAppAux 256 stx []

private def stxIdentStr? : Stx → Option String
  | .ident _ _ fn => some (Name.toStringTotal (FName.toIxName fn))
  | _ => none

/-- If `stx` is a leading-dot shorthand `.name`, return `some "name"`. -/
private def stxLeadingDot? (stx : Stx) : Option String :=
  if Syntax.isOfKindF stx SyntaxKindF.projTerm &&
     Syntax.isOfKindF (Syntax.getArg stx 0) SyntaxKindF.holeTerm then
    stxIdentStr? (Syntax.getArg stx 2)
  else
    none

/-- Parse a `DataType` annotation inside `let x : T := ...` or `(e : T)`. -/
def parseTypeStx (env : SchemaEnv) : Nat → Stx → Except IxonDataError DataType
  | 0, _ => .error .fuelExhausted
  | fuel + 1, stx =>
    if Syntax.isOfKindF stx SyntaxKindF.binOpTerm then
      let lhs := Syntax.getArg stx 0
      let op := Syntax.getAtomVal (Syntax.getArg stx 1)
      let rhs := Syntax.getArg stx 2
      if op == "×" || op == "*" then do
        let t1 ← parseTypeStx env fuel lhs
        let t2 ← parseTypeStx env fuel rhs
        return .prod t1 t2
      else
        .error (.unsupportedSyntax s!"unsupported type operator `{op}`")
    else
      let (head, args) := unfoldApp stx
      match stxIdentStr? head, args with
      | some "Nat", [] => .ok .nat
      | some "Int", [] => .ok .int
      | some "Bool", [] => .ok .bool
      | some "String", [] => .ok .string
      | some "ByteArray", [] => .ok .byteArray
      | some "Address", [] | some "Ix.Address", [] => .ok .address
      | some "List", [a] => .list <$> parseTypeStx env fuel a
      | some "Array", [a] => .array <$> parseTypeStx env fuel a
      | some "Option", [a] => .option <$> parseTypeStx env fuel a
      | some "Prod", [a, b] => do
        let t1 ← parseTypeStx env fuel a
        let t2 ← parseTypeStx env fuel b
        return .prod t1 t2
      | some nm, [] =>
        match env.resolveTypeName? nm with
        | some canonical => .ok (.named canonical)
        | none => .error (.unknownSchema nm)
      | _, _ =>
        .error (.unsupportedSyntax s!"unsupported type annotation `{Syntax.format 32 stx}`")

private def parseNatFromNumLit (stx : Stx) : Except IxonDataError Nat :=
  if Syntax.isOfKindF stx SyntaxKindF.numLit then
    let atomSym := Syntax.getAtomSym (Syntax.getArg stx 0)
    match parseNatLiteralSym atomSym with
    | some n => .ok n
    | none => .error (.parseError s!"invalid numeric literal `{Sym.toString atomSym}`")
  else
    .error (.unsupportedSyntax s!"expected numeric literal, got `{Syntax.format 16 stx}`")

private def parseAddressFromHashRef (stx : Stx) : Except IxonDataError Address :=
  if Syntax.isOfKindF stx SyntaxKindF.hashRef then
    let hex := Sym.toString (Syntax.getAtomSym (Syntax.getArg stx 0))
    if hex.length != 128 then
      .error (.malformedHash ("#" ++ hex) s!"expected 128 hex digits (64 B B2M16), got {hex.length}")
    else if !hex.toList.all isLowerHex then
      .error (.malformedHash ("#" ++ hex) "expected lowercase hex digits")
    else
      match Address.fromString hex with
      | some addr => .ok addr
      | none => .error (.malformedHash ("#" ++ hex) "failed decoding 64-byte B2M16 address")
  else
    .error (.typeMismatch .address s!"expected #<128-hex> B2M16 literal, got `{Syntax.format 16 stx}`")

private def elabByteList : List Stx → Except IxonDataError ByteArray
  | xs => go xs ByteArray.empty
where
  go : List Stx → ByteArray → Except IxonDataError ByteArray
    | [], acc => .ok acc
    | s :: rest, acc => do
      let n ← parseNatFromNumLit s
      if n < 256 then
        go rest (acc.push n.toUInt8)
      else
        .error (.byteOutOfRange n)

private def parseStructFieldAssigns (structName : String) (fieldsNode : Stx) :
    Except IxonDataError (List (String × Stx)) :=
  go (Syntax.getArgs fieldsNode).toList []
where
  go : List Stx → List (String × Stx) → Except IxonDataError (List (String × Stx))
    | [], acc => .ok acc.reverse
    | item :: rest, acc =>
      if !Syntax.isOfKindF item SyntaxKindF.structFieldAssign then
        .error (.unsupportedSyntax s!"expected structure field assignment in `{structName}`")
      else
        match stxIdentStr? (Syntax.getArg item 0) with
        | none => .error (.unsupportedSyntax s!"invalid field name in `{structName}`")
        | some fname =>
          if fname == "_rest" || fname == "_proj" then
            .error (.forbiddenConstruct fname s!"wildcard/projection field `{fname}` forbidden in `{structName}`")
          else if acc.any (fun p => p.1 == fname) then
            .error (.duplicateField structName fname)
          else
            go rest ((fname, Syntax.getArg item 2) :: acc)

private def lookupLocal (locals : List (String × DataType × DataVal)) (name : String) :
    Option (DataType × DataVal) :=
  (locals.find? (fun e => e.1 == name)).map (fun e => (e.2.1, e.2.2))

private def projectFieldFromVal (env : SchemaEnv) (ty : DataType) (val : DataVal)
    (fieldName : String) : Except IxonDataError (DataType × DataVal) :=
  match ty, val with
  | .named tn, .structVal _ fs =>
    match env.findStruct? tn with
    | some spec =>
      match spec.fields.find? (fun f => f.name == fieldName), fs.find? (fun p => p.1 == fieldName) with
      | some fspec, some (_, fval) => .ok (fspec.ty, fval)
      | _, _ => .error (.unknownField spec.name fieldName)
    | none => .error (.unknownSchema tn)
  | _, _ => .error (.unsupportedSyntax s!"cannot project field `.{fieldName}` from non-structure value")

private def resolveDottedLocal (env : SchemaEnv) (locals : List (String × DataType × DataVal))
    (fullName : String) : Option (Except IxonDataError (DataType × DataVal)) :=
  match fullName.splitOn "." with
  | [] => none
  | [single] =>
    (lookupLocal locals single).map .ok
  | base :: projFields =>
    match lookupLocal locals base with
    | none => none
    | some (ty0, val0) =>
      let rec step (ty : DataType) (val : DataVal) : List String → Except IxonDataError (DataType × DataVal)
        | [] => .ok (ty, val)
        | f :: fs => do
          let (ty', val') ← projectFieldFromVal env ty val f
          step ty' val' fs
      some (step ty0 val0 projFields)

mutual

/-- Bidirectional **checking** mode: elaborate `stx` against expected `DataType`. -/
def elabCheck (env : SchemaEnv) (locals : List (String × DataType × DataVal))
    (fuel : Nat) (expected : DataType) (stx : Stx) : Except IxonDataError DataVal :=
  match fuel with
  | 0 => .error .fuelExhausted
  | fuel + 1 =>
    -- 1. `let x (: T)? := rhs; body`
    if Syntax.isOfKindF stx SyntaxKindF.letTerm then
      let bPref := Syntax.getArg stx 1
      let extraBinders := Syntax.getArgs (Syntax.getArg stx 3)
      if !Syntax.isNone bPref && Syntax.getNumArgs bPref > 0 then
        .error (.forbiddenConstruct "let-mode" "substructural let modifiers forbidden in pure-data .ixon")
      else if !extraBinders.isEmpty then
        .error (.forbiddenConstruct "let-fn" "parameterized `let` bindings forbidden in pure-data .ixon")
      else
        match stxIdentStr? (Syntax.getArg stx 2) with
        | none => .error (.unsupportedSyntax "expected identifier in `let` binding")
        | some varName =>
          let optTyNode := Syntax.getArg stx 4
          let rhsStx := Syntax.getArg stx 6
          let bodyStx := Syntax.getArg stx 8
          let rhsRes : Except IxonDataError (DataType × DataVal) :=
            if Syntax.getNumArgs optTyNode >= 3 then do
              let annTy ← parseTypeStx env fuel (Syntax.getArg optTyNode 2)
              let rhsVal ← elabCheck env locals fuel annTy rhsStx
              return (annTy, rhsVal)
            else
              elabSynth env locals fuel rhsStx
          match rhsRes with
          | .error e => .error e
          | .ok (varTy, varVal) =>
            elabCheck env ((varName, varTy, varVal) :: locals) fuel expected bodyStx
    -- 2. Type ascription `(e : T)`
    else if Syntax.isOfKindF stx SyntaxKindF.typeAscription then do
      let annTy ← parseTypeStx env fuel (Syntax.getArg stx 4)
      if annTy != expected then
        throw (.typeMismatch expected s!"type ascription `{annTy.render}` disagrees with expected `{expected.render}`")
      elabCheck env locals fuel expected (Syntax.getArg stx 1)
    -- 3. Structure literal `{ f := v, ... }` or `{ base with f := v, ... }`
    else if Syntax.isOfKindF stx SyntaxKindF.structInst then
      match expected with
      | .named tn =>
        match env.findStruct? tn with
        | none => .error (.unknownSchema tn)
        | some spec => do
          let baseNode := Syntax.getArg stx 1
          let fieldsNode := Syntax.getArg stx 2
          let baseFields? : Option (List (String × DataVal)) ←
            if Syntax.isNone baseNode then
              pure none
            else do
              let bv ← elabCheck env locals fuel (.named spec.name) baseNode
              match bv with
              | .structVal _ bfs => pure (some bfs)
              | _ => throw (.typeMismatch (.named spec.name) "structure `with` base did not evaluate to a structure")
          let assignedStxs ← parseStructFieldAssigns spec.name fieldsNode
          -- Validate no unknown field names
          for (fname, _) in assignedStxs do
            if !spec.fields.any (fun f => f.name == fname) then
              throw (.unknownField spec.name fname)
          -- Materialize fields in canonical schema order (explicit > base > schema default > error)
          let mut outFields : List (String × DataVal) := []
          for fspec in spec.fields do
            let fval ←
              match assignedStxs.find? (fun p => p.1 == fspec.name) with
              | some (_, vstx) => elabCheck env locals fuel fspec.ty vstx
              | none =>
                match baseFields? >>= (fun bfs => bfs.find? (fun p => p.1 == fspec.name)) with
                | some (_, bval) => pure bval
                | none =>
                  match fspec.default? with
                  | some dval => pure dval
                  | none => throw (.missingRequiredField spec.name fspec.name)
            outFields := outFields ++ [(fspec.name, fval)]
          return .structVal spec.name outFields
      | _ => .error (.typeMismatch expected "structure literal `{ ... }` requires a structure schema type")
    -- 4. Anonymous constructor `⟨a, b, ...⟩`
    else if Syntax.isOfKindF stx SyntaxKindF.anonCtor then
      let elems := (Syntax.getArgs (Syntax.getArg stx 1)).toList
      elabAnonCtor env locals fuel expected elems
    -- 5. Tuple literal `(a, b, ...)`
    else if Syntax.isOfKindF stx SyntaxKindF.tupleTerm then
      if Syntax.getNumArgs stx < 4 then
        .error (.typeMismatch expected "empty tuple `()` is not valid for this schema type")
      else
        let first := Syntax.getArg stx 1
        let rest := (Syntax.getArgs (Syntax.getArg stx 3)).toList
        elabTupleElems env locals fuel expected (first :: rest)
    -- 6. List literal `[a, b, ...]`
    else if Syntax.isOfKindF stx SyntaxKindF.listLit then
      let elems := (Syntax.getArgs (Syntax.getArg stx 1)).toList
      match expected with
      | .list eTy => do
        let vals ← elabListElems env locals fuel eTy elems
        return .list eTy vals
      | .byteArray =>
        .byteArray <$> elabByteList elems
      | _ => .error (.typeMismatch expected "list literal `[...]` requires `List` or `ByteArray`")
    -- 7. Numeric literal
    else if Syntax.isOfKindF stx SyntaxKindF.numLit then do
      let n ← parseNatFromNumLit stx
      match expected with
      | .nat => return .nat n
      | .int => return .int (.ofNat n)
      | _ => throw (.typeMismatch expected s!"numeric literal `{n}`")
    -- 8. Unary negation `-n`
    else if Syntax.isOfKindF stx SyntaxKindF.unaryOpTerm then
      let op := Syntax.getAtomVal (Syntax.getArg stx 0)
      let operand := Syntax.getArg stx 1
      if op == "-" then
        match expected with
        | .int => do
          let inner ← elabCheck env locals fuel .int operand
          match inner with
          | .int i => return .int (-i)
          | _ => throw (.typeMismatch .int "invalid operand to unary `-`")
        | _ => .error (.typeMismatch expected "unary `-` requires `Int` (not `Nat` or other types)")
      else
        .error (.unsupportedSyntax s!"unsupported unary operator `{op}`")
    -- 9. String literal
    else if Syntax.isOfKindF stx SyntaxKindF.strLit then
      match expected with
      | .string => return .string (Sym.toString (Syntax.getAtomSym (Syntax.getArg stx 0)))
      | _ => .error (.typeMismatch expected "string literal")
    -- 10. `#<128-hex>` `B2M16` `Address` literal
    else if Syntax.isOfKindF stx SyntaxKindF.hashRef then
      match expected with
      | .address => .address <$> parseAddressFromHashRef stx
      | _ => .error (.typeMismatch expected "`#<128-hex>` literal requires `Address`")
    -- 11. Projection `expr.field` (non-leading-dot)
    else if Syntax.isOfKindF stx SyntaxKindF.projTerm &&
            !Syntax.isOfKindF (Syntax.getArg stx 0) SyntaxKindF.holeTerm then do
      let (baseTy, baseVal) ← elabSynth env locals fuel (Syntax.getArg stx 0)
      match stxIdentStr? (Syntax.getArg stx 2) with
      | none => throw (.unsupportedSyntax "expected field identifier in projection")
      | some fname =>
        let (fTy, fVal) ← projectFieldFromVal env baseTy baseVal fname
        if fTy == expected then return fVal
        else throw (.typeMismatch expected s!"projected field `.{fname}` has type `{fTy.render}`")
    -- 12. Applications, array literals `#[...]`, `ByteArray.mk`/`ofHex`, `.ctor` shorthand, `some`/`none`, `true`/`false`, locals
    else
      let (head, args) := unfoldApp stx
      -- 12a. Array literal `#[a, b]` (parsed by `Ix.Frontend` as `Array.mk [a, b]`)
      if stxIdentStr? head == some "Array.mk" && args.length == 1 &&
         Syntax.isOfKindF args.head! SyntaxKindF.listLit then
        let elems := (Syntax.getArgs (Syntax.getArg args.head! 1)).toList
        match expected with
        | .array eTy => do
          let vals ← elabListElems env locals fuel eTy elems
          return .array eTy vals
        | .byteArray =>
          .byteArray <$> elabByteList elems
        | _ => .error (.typeMismatch expected "array literal `#[...]` requires `Array` or `ByteArray`")
      -- 12b. `ByteArray.mk #[...]` / `ByteArray.mk [...]` / `ByteArray.ofHex "..."`
      else if stxIdentStr? head == some "ByteArray.mk" && args.length == 1 then
        match expected with
        | .byteArray => elabCheck env locals fuel .byteArray args.head!
        | _ => .error (.typeMismatch expected "`ByteArray.mk` requires `ByteArray`")
      else if stxIdentStr? head == some "ByteArray.ofHex" && args.length == 1 then
        match expected with
        | .byteArray => do
          let sv ← elabCheck env locals fuel .string args.head!
          match sv with
          | .string hex =>
            match bytesOfHex hex with
            | some bs => return .byteArray bs
            | none => throw (.invalidHexBytes hex)
          | _ => throw (.typeMismatch .string "`ByteArray.ofHex` expects a String")
        | _ => .error (.typeMismatch expected "`ByteArray.ofHex` requires `ByteArray`")
      -- 12c. Leading-dot constructor `.ctor arg1 ...`
      else if let some ctorName := stxLeadingDot? head then
        elabDotCtor env locals fuel expected ctorName args
      -- 12d. Plain or qualified identifier / constructor / local variable
      else match stxIdentStr? head with
      | some nm =>
        -- Check local variable / dotted local field projection first (when 0 args)
        if args.isEmpty then
          match resolveDottedLocal env locals nm with
          | some (.ok (lTy, lVal)) =>
            if lTy == expected then .ok lVal
            else .error (.typeMismatch expected s!"local `{nm}` has type `{lTy.render}`")
          | some (.error e) => .error e
          | none => elabNamedAtom env locals fuel expected nm []
        else
          elabNamedAtom env locals fuel expected nm args
      | none =>
        .error (.unsupportedSyntax s!"unsupported expression `{Syntax.format 32 stx}` for type `{expected.render}`")

/-- Elaborate a dot-shorthand constructor `.ctorName args...` against expected `DataType`. -/
def elabDotCtor (env : SchemaEnv) (locals : List (String × DataType × DataVal))
    (fuel : Nat) (expected : DataType) (ctorName : String) (args : List Stx) :
    Except IxonDataError DataVal :=
  match fuel with
  | 0 => .error .fuelExhausted
  | fuel + 1 =>
    match expected with
    | .bool =>
      if ctorName == "true" && args.isEmpty then .ok (.bool true)
      else if ctorName == "false" && args.isEmpty then .ok (.bool false)
      else .error (.unknownConstructor "Bool" ctorName)
    | .option eTy =>
      if ctorName == "none" then
        if args.isEmpty then .ok (.option eTy none)
        else .error (.arityMismatch "Option.none" 0 args.length)
      else if ctorName == "some" then
        match args with
        | [a] => do
          let v ← elabCheck env locals fuel eTy a
          return .option eTy (some v)
        | _ => .error (.arityMismatch "Option.some" 1 args.length)
      else
        .error (.unknownConstructor "Option" ctorName)
    | .byteArray =>
      if ctorName == "empty" && args.isEmpty then .ok (.byteArray ByteArray.empty)
      else .error (.unknownConstructor "ByteArray" ctorName)
    | .named tn =>
      match env.resolveDecl? tn with
      | some (.inductDecl ind) =>
        match ind.ctors.find? (fun c => c.name == ctorName) with
        | none => .error (.unknownConstructor ind.name ctorName)
        | some cs =>
          if args.length != cs.argTys.length then
            .error (.arityMismatch s!"{ind.name}.{ctorName}" cs.argTys.length args.length)
          else do
            let argVals ← elabArgTys env locals fuel cs.argTys args
            return .ctorVal ind.name ctorName argVals
      | some (.structDecl spec) =>
        if ctorName == spec.ctorName then
          elabAnonCtor env locals fuel (.named spec.name) args
        else
          .error (.unknownConstructor spec.name ctorName)
      | none => .error (.unknownSchema tn)
    | _ => .error (.typeMismatch expected s!"dot-shorthand `.{ctorName}` cannot inhabit `{expected.render}`")

/-- Elaborate a named atom or constructor application (`true`, `false`, `some`, `none`,
`ByteArray.empty`, `TypeName.ctor ...`). -/
def elabNamedAtom (env : SchemaEnv) (locals : List (String × DataType × DataVal))
    (fuel : Nat) (expected : DataType) (nm : String) (args : List Stx) :
    Except IxonDataError DataVal :=
  match fuel with
  | 0 => .error .fuelExhausted
  | fuel + 1 =>
    match expected with
    | .bool =>
      if (nm == "true" || nm == "Bool.true") && args.isEmpty then .ok (.bool true)
      else if (nm == "false" || nm == "Bool.false") && args.isEmpty then .ok (.bool false)
      else .error (.typeMismatch .bool s!"unexpected identifier `{nm}`")
    | .option eTy =>
      if nm == "none" || nm == "Option.none" then
        if args.isEmpty then .ok (.option eTy none)
        else .error (.arityMismatch nm 0 args.length)
      else if nm == "some" || nm == "Option.some" then
        match args with
        | [a] => (.option eTy ∘ some) <$> elabCheck env locals fuel eTy a
        | _ => .error (.arityMismatch nm 1 args.length)
      else
        .error (.typeMismatch expected s!"unexpected identifier `{nm}`")
    | .byteArray =>
      if nm == "ByteArray.empty" && args.isEmpty then .ok (.byteArray ByteArray.empty)
      else .error (.typeMismatch .byteArray s!"unexpected identifier `{nm}`")
    | .named tn =>
      match env.resolveDecl? tn with
      | some (.inductDecl ind) =>
        let parts := nm.splitOn "."
        let lastSeg := parts.getLastD nm
        let prefixStr := ".".intercalate parts.dropLast
        let matchesType :=
          prefixStr == ind.name ||
          ind.name.endsWith ("." ++ prefixStr)
        if parts.length ≥ 2 && matchesType then
          elabDotCtor env locals fuel (.named ind.name) lastSeg args
        else
          .error (.typeMismatch (.named ind.name) s!"unexpected identifier `{nm}`")
      | some (.structDecl spec) =>
        let parts := nm.splitOn "."
        let lastSeg := parts.getLastD nm
        let prefixStr := ".".intercalate parts.dropLast
        let matchesType :=
          prefixStr == spec.name ||
          spec.name.endsWith ("." ++ prefixStr)
        if parts.length ≥ 2 && matchesType && lastSeg == spec.ctorName then
          elabAnonCtor env locals fuel (.named spec.name) args
        else
          .error (.typeMismatch (.named spec.name) s!"unexpected identifier `{nm}`")
      | none => .error (.unknownSchema tn)
    | _ => .error (.typeMismatch expected s!"unexpected identifier `{nm}`")

/-- Elaborate `⟨e1, e2, ...⟩` against `Prod`, `StructSpec`, or single-ctor `InductiveSpec`. -/
def elabAnonCtor (env : SchemaEnv) (locals : List (String × DataType × DataVal))
    (fuel : Nat) (expected : DataType) (elems : List Stx) :
    Except IxonDataError DataVal :=
  match fuel with
  | 0 => .error .fuelExhausted
  | fuel + 1 =>
    match expected with
    | .prod t1 t2 => elabTupleElems env locals fuel (.prod t1 t2) elems
    | .named tn =>
      match env.resolveDecl? tn with
      | some (.structDecl spec) =>
        if elems.length != spec.fields.length then
          .error (.arityMismatch s!"{spec.name}.{spec.ctorName}" spec.fields.length elems.length)
        else do
          let argVals ← elabArgTys env locals fuel (spec.fields.map (·.ty)) elems
          return .structVal spec.name (List.zip (spec.fields.map (·.name)) argVals)
      | some (.inductDecl ind) =>
        match ind.ctors with
        | [cs] =>
          if elems.length != cs.argTys.length then
            .error (.arityMismatch s!"{ind.name}.{cs.name}" cs.argTys.length elems.length)
          else do
            let argVals ← elabArgTys env locals fuel cs.argTys elems
            return .ctorVal ind.name cs.name argVals
        | _ => .error (.typeMismatch (.named ind.name) "anonymous constructor `⟨...⟩` requires a single-constructor type")
      | none => .error (.unknownSchema tn)
    | _ => .error (.typeMismatch expected "anonymous constructor `⟨...⟩` requires a product or structure type")

/-- Elaborate right-nested tuple elements against `.prod`. -/
def elabTupleElems (env : SchemaEnv) (locals : List (String × DataType × DataVal))
    (fuel : Nat) (expected : DataType) (elems : List Stx) :
    Except IxonDataError DataVal :=
  match fuel with
  | 0 => .error .fuelExhausted
  | fuel + 1 =>
    match expected, elems with
    | .prod t1 t2, [a, b] => do
      let v1 ← elabCheck env locals fuel t1 a
      let v2 ← elabCheck env locals fuel t2 b
      return .prod v1 v2
    | .prod t1 t2, a :: rest => do
      let v1 ← elabCheck env locals fuel t1 a
      let v2 ← elabTupleElems env locals fuel t2 rest
      return .prod v1 v2
    | _, _ => .error (.typeMismatch expected s!"tuple arity mismatch ({elems.length} elements)")

def elabListElems (env : SchemaEnv) (locals : List (String × DataType × DataVal))
    (fuel : Nat) (elemTy : DataType) : List Stx → Except IxonDataError (List DataVal)
  | [] => .ok []
  | e :: es =>
    match fuel with
    | 0 => .error .fuelExhausted
    | fuel + 1 => do
      let v ← elabCheck env locals fuel elemTy e
      let vs ← elabListElems env locals fuel elemTy es
      return v :: vs

def elabArgTys (env : SchemaEnv) (locals : List (String × DataType × DataVal))
    (fuel : Nat) : List DataType → List Stx → Except IxonDataError (List DataVal)
  | [], [] => .ok []
  | t :: ts, e :: es =>
    match fuel with
    | 0 => .error .fuelExhausted
    | fuel + 1 => do
      let v ← elabCheck env locals fuel t e
      let vs ← elabArgTys env locals fuel ts es
      return v :: vs
  | ts, es => .error (.arityMismatch "<args>" ts.length es.length)

/-- Bidirectional **synthesis** mode (used for unannotated `let x := rhs; ...` bindings). -/
def elabSynth (env : SchemaEnv) (locals : List (String × DataType × DataVal))
    (fuel : Nat) (stx : Stx) : Except IxonDataError (DataType × DataVal) :=
  match fuel with
  | 0 => .error .fuelExhausted
  | fuel + 1 =>
    if Syntax.isOfKindF stx SyntaxKindF.typeAscription then do
      let annTy ← parseTypeStx env fuel (Syntax.getArg stx 4)
      let v ← elabCheck env locals fuel annTy (Syntax.getArg stx 1)
      return (annTy, v)
    else if Syntax.isOfKindF stx SyntaxKindF.numLit then do
      let n ← parseNatFromNumLit stx
      return (.nat, .nat n)
    else if Syntax.isOfKindF stx SyntaxKindF.unaryOpTerm then
      if Syntax.getAtomVal (Syntax.getArg stx 0) == "-" then do
        let v ← elabCheck env locals fuel .int stx
        return (.int, v)
      else .error (.missingExpectedType (Syntax.format 24 stx))
    else if Syntax.isOfKindF stx SyntaxKindF.strLit then
      .ok (.string, .string (Sym.toString (Syntax.getAtomSym (Syntax.getArg stx 0))))
    else if Syntax.isOfKindF stx SyntaxKindF.hashRef then do
      let a ← parseAddressFromHashRef stx
      return (.address, .address a)
    else if Syntax.isOfKindF stx SyntaxKindF.tupleTerm && Syntax.getNumArgs stx >= 4 then do
      let first := Syntax.getArg stx 1
      let rest := (Syntax.getArgs (Syntax.getArg stx 3)).toList
      match rest with
      | [second] => do
        let (t1, v1) ← elabSynth env locals fuel first
        let (t2, v2) ← elabSynth env locals fuel second
        return (.prod t1 t2, .prod v1 v2)
      | _ => .error (.missingExpectedType "annotate multi-element tuple type in `let`")
    else
      let (head, args) := unfoldApp stx
      if stxIdentStr? head == some "ByteArray.mk" && args.length == 1 then do
        let v ← elabCheck env locals fuel .byteArray stx
        return (.byteArray, v)
      else if stxIdentStr? head == some "ByteArray.ofHex" && args.length == 1 then do
        let v ← elabCheck env locals fuel .byteArray stx
        return (.byteArray, v)
      else match stxIdentStr? head with
      | some "true" | some "Bool.true" =>
        if args.isEmpty then .ok (.bool, .bool true) else .error (.arityMismatch "true" 0 args.length)
      | some "false" | some "Bool.false" =>
        if args.isEmpty then .ok (.bool, .bool false) else .error (.arityMismatch "false" 0 args.length)
      | some "ByteArray.empty" =>
        if args.isEmpty then .ok (.byteArray, .byteArray ByteArray.empty) else .error (.arityMismatch "ByteArray.empty" 0 args.length)
      | some nm =>
        if args.isEmpty then
          match resolveDottedLocal env locals nm with
          | some r => r
          | none => .error (.missingExpectedType s!"cannot synthesize type of `{nm}`")
        else
          .error (.missingExpectedType s!"annotate type of `let` binding `{Syntax.format 24 stx}`")
      | none =>
        .error (.missingExpectedType s!"annotate type of `let` binding `{Syntax.format 24 stx}`")

end

/-- Parse an ergonomic `.ixon` pure-data document via `Ix.Frontend.Parser.Term.parseTerm`,
validate the fail-closed pure-data subset, and bidirectionally elaborate against `env`. -/
def parseAndElab (env : SchemaEnv) (src : String) (expected? : Option DataType := none)
    (fuel : Nat := 1024) : Except IxonDataError (DataType × DataVal) := do
  let (headerSchema?, bodySrc) ← splitSchemaHeader src
  -- Run fail-closed pre-scan on the body before invoking `Ix.Frontend.Parser.Term`
  preScanSource bodySrc
  -- Resolve expected DataType from optional `schema T` header and/or caller-supplied `expected?`
  let targetTy : DataType ←
    match headerSchema?, expected? with
    | some hName, some expTy =>
      match env.resolveTypeName? hName with
      | none => throw (.unknownSchema hName)
      | some canonical =>
        let hdrTy := DataType.named canonical
        if hdrTy == expTy then pure expTy
        else throw (.schemaMismatch canonical expTy.render)
    | some hName, none =>
      match env.resolveTypeName? hName with
      | none => throw (.unknownSchema hName)
      | some canonical => pure (.named canonical)
    | none, some expTy => pure expTy
    | none, none => throw (.missingExpectedType "provide either a `schema TypeName` header or an expected `DataType`")
  -- Parse strictly using our pure `Ix.Frontend.Parser.Term.parseTerm`
  let stx ← match Ix.Frontend.Parser.parseTerm bodySrc with
    | .ok s => pure s
    | .error msg => throw (.parseError msg)
  -- Enforce fail-closed pure-data AST subset
  validatePureDataStx fuel stx
  -- Elaborate bidirectionally to canonical closed `DataVal`
  let val ← elabCheck env [] fuel targetTy stx
  return (targetTy, val)

end IxDE.IxonData

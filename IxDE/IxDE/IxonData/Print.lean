import IxDE.IxonData.Schema

/-!
# `IxDE.IxonData.Print` — Schema-Aware Ergonomic `.ixon` Pretty-Printer

Renders any canonical `DataVal` back into clean, human- & agent-readable
ergonomic `.ixon` text:
- Optional `schema <TypeName>` header (`includeSchemaHeader`).
- Optional default omission (`omitDefaults`) so emitted configs stay terse while
  preserving bit-exact `64 B` `B2M16` address invariance on re-parse!
- Clean Lean-style syntax: `{ field := val, ... }`, `.ctor`, `[...]`, `#[...]`,
  `⟨a, b⟩`, `#<128-hex>`, escaped strings, `ByteArray.mk #[...]`.

Zero JSON, zero `partial`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxonData

/-- Formatting options for ergonomic `.ixon` printing. -/
structure PrintConfig where
  includeSchemaHeader : Bool := true
  omitDefaults : Bool := false
  indentStep : Nat := 2
  deriving BEq, Repr, Inhabited

private def mkIndent (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

private def hexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + n - 10)

/-- Escape a Lean string literal deterministically (round-trips through `Ix.Frontend.Parser`). -/
def escapeIxonString (s : String) : String :=
  "\"" ++ go s.toList ++ "\""
where
  go : List Char → String
    | [] => ""
    | c :: cs =>
      let piece :=
        if c == '"' then "\\\""
        else if c == '\\' then "\\\\"
        else if c == '\n' then "\\n"
        else if c == '\t' then "\\t"
        else if c == '\r' then "\\r"
        else if c.toNat < 0x20 || c.toNat == 0x7f then
          "\\x" ++ String.ofList [hexDigitChar (c.toNat / 16), hexDigitChar (c.toNat % 16)]
        else
          String.singleton c
      piece ++ go cs

private def isAtomicVal : DataVal → Bool
  | .nat _ | .bool _ | .string _ | .address _ | .list _ _ | .array _ _ | .prod _ _ | .structVal _ _ => true
  | .int (.ofNat _) => true
  | .int (.negSucc _) => false
  | .byteArray bs => bs.size == 0
  | .option _ none => true
  | .option _ (some _) => false
  | .ctorVal _ _ [] => true
  | .ctorVal _ _ (_ :: _) => false

private def isSimpleScalar : DataVal → Bool
  | .nat _ | .int _ | .bool _ | .string _ | .address _ => true
  | .option _ none => true
  | .ctorVal _ _ [] => true
  | _ => false

/-- Schema-aware recursive ergonomic pretty-printer (fuel-bounded, zero `partial`). -/
def printValAux (env : SchemaEnv) (cfg : PrintConfig) : Nat → Nat → DataVal → String
  | 0, _, _ => "<depth-limit>"
  | fuel + 1, indent, v =>
    match v with
    | .nat n => toString n
    | .int (.ofNat n) => toString n
    | .int (.negSucc n) => s!"-{n + 1}"
    | .bool true => "true"
    | .bool false => "false"
    | .string s => escapeIxonString s
    | .address a => "#" ++ toString a
    | .byteArray bs =>
      if bs.size == 0 then "ByteArray.empty"
      else
        let parts := bs.data.toList.map (fun b => s!"0x{hexOfByte b}")
        "ByteArray.mk #[" ++ ", ".intercalate parts ++ "]"
    | .list _ xs =>
      printSeq env cfg fuel indent "[" "]" xs
    | .array _ xs =>
      printSeq env cfg fuel indent "#[" "]" xs
    | .option _ none => ".none"
    | .option _ (some x) =>
      let inner := printValAux env cfg fuel indent x
      if isAtomicVal x then s!".some {inner}" else s!".some ({inner})"
    | .prod a b =>
      let sa := printValAux env cfg fuel indent a
      let sb := printValAux env cfg fuel indent b
      s!"⟨{sa}, {sb}⟩"
    | .ctorVal _ cn [] => s!".{cn}"
    | .ctorVal _ cn args =>
      let rendered := args.map fun a =>
        let s := printValAux env cfg fuel indent a
        if isAtomicVal a then s else s!"({s})"
      s!".{cn} " ++ " ".intercalate rendered
    | .structVal tn fs =>
      let spec? := env.findStruct? tn
      let visible :=
        if cfg.omitDefaults then
          match spec? with
          | some spec =>
            fs.filter fun (fname, fval) =>
              match spec.fields.find? (fun f => f.name == fname) with
              | some fspec =>
                match fspec.default? with
                | some dval => fval != dval
                | none => true
              | none => true
          | none => fs
        else fs
      match visible with
      | [] => "{}"
      | _ =>
        if visible.length ≤ 3 && visible.all (fun p => isSimpleScalar p.2) then
          let inline := visible.map fun (k, fv) =>
            s!"{k} := {printValAux env cfg fuel indent fv}"
          "{ " ++ ", ".intercalate inline ++ " }"
        else
          let childInd := indent + cfg.indentStep
          let pad := mkIndent childInd
          let lines := visible.map fun (k, fv) =>
            s!"{pad}{k} := {printValAux env cfg fuel childInd fv}"
          "{\n" ++ ",\n".intercalate lines ++ "\n" ++ mkIndent indent ++ "}"
where
  printSeq (env : SchemaEnv) (cfg : PrintConfig) (fuel indent : Nat)
      (openTok closeTok : String) (xs : List DataVal) : String :=
    match xs with
    | [] => openTok ++ closeTok
    | _ =>
      if xs.length ≤ 4 && xs.all isSimpleScalar then
        let items := xs.map (printValAux env cfg fuel indent)
        openTok ++ ", ".intercalate items ++ closeTok
      else
        let childInd := indent + cfg.indentStep
        let pad := mkIndent childInd
        let lines := xs.map fun x => pad ++ printValAux env cfg fuel childInd x
        openTok ++ "\n" ++ ",\n".intercalate lines ++ "\n" ++ mkIndent indent ++ closeTok

/-- Render a `DataVal` to ergonomic `.ixon` expression text (without `schema` header). -/
def printVal (env : SchemaEnv) (v : DataVal) (cfg : PrintConfig := {}) (fuel : Nat := 1024) : String :=
  printValAux env cfg fuel 0 v

/-- Render a complete ergonomic `.ixon` document, optionally prefixed with `schema TypeName`. -/
def printDocument (env : SchemaEnv) (ty : DataType) (v : DataVal)
    (cfg : PrintConfig := {}) (fuel : Nat := 1024) : String :=
  let body := printVal env v cfg fuel
  if cfg.includeSchemaHeader then
    match ty with
    | .named tn => s!"schema {tn}\n\n{body}\n"
    | _ => body ++ "\n"
  else
    body ++ "\n"

end IxDE.IxonData

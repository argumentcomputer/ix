import Aiur.Mutable.Eval
import Aiur.Frontend

set_option backward.do.legacy false

/-! # Mutable Aiur Surface Frontend (`Aiur.Mutable.Frontend`)

Surface syntax categories and elaborators (`aiur_mut⟦ ... ⟧` and `aiur_mut% "..."`)
lowering directly to `MutProgram Nat` with compile-time type and effect checking.

Supports:
- Program headers: optional leading `no_memo;` (disables pure-function call memoization globally)
- Types: `Field`, `()`, `(T1, T2, ...)`, `&T`, `&mut T`, `&mut [T]`, nominal enum types
- Declarations: `enum`, `fn` (`isMutable := false`), `mut fn` (`isMutable := true`),
  `table`, `map`
- Statements and expressions: `let pat = e1; e2`, sequencing `e1; e2`, blocks `{ ... }`,
  literals, variables, tuples, projections `e.0` / `e.1.0`, enum constructors,
  arithmetic `+`, `-`, `*`, `/`, unary `-`, immutable memory `&e` / `*e` / `ptr_eq`,
  mutable RAM `alloc(e)` / `&mut e` / `read(p)` / `write(p, v)` / `mut_ptr_eq`,
  mutable slices `alloc_slice(init, len)` / `slice_len(s)` / `slice_read(s, i)` /
  `slice_write(s, i, v)` / `slice_sub(s, start, len)`,
  `assert_eq!` / `constrain_eq!`, `hint::<T>(...)`, `match`, and function calls.
-/

namespace Aiur.Mutable

open Lean Elab Term

declare_syntax_cat aiur_mut_type (behavior := symbol)
declare_syntax_cat aiur_mut_expr (behavior := symbol)
declare_syntax_cat aiur_mut_body (behavior := symbol)
declare_syntax_cat aiur_mut_pattern (behavior := symbol)
declare_syntax_cat aiur_mut_arm (behavior := symbol)
declare_syntax_cat aiur_mut_param (behavior := symbol)
declare_syntax_cat aiur_mut_function (behavior := symbol)
declare_syntax_cat aiur_mut_constructor (behavior := symbol)
declare_syntax_cat aiur_mut_enum (behavior := symbol)
declare_syntax_cat aiur_mut_table (behavior := symbol)
declare_syntax_cat aiur_mut_map (behavior := symbol)
declare_syntax_cat aiur_mut_decl (behavior := symbol)
declare_syntax_cat aiur_mut_program (behavior := symbol)

-- Types
syntax:75 (name := mutStxDblMutSliceTy) atomic("&&" &"mut" "[") aiur_mut_type "]" : aiur_mut_type
syntax:75 (name := mutStxDblMutPtrTy) atomic("&&" &"mut") aiur_mut_type:75 : aiur_mut_type
syntax:75 (name := mutStxDblPtrTy) "&&" aiur_mut_type:75 : aiur_mut_type
syntax:75 (name := mutStxMutSliceTy) atomic("&" &"mut" "[") aiur_mut_type "]" : aiur_mut_type
syntax:75 (name := mutStxMutPtrTy) atomic("&" &"mut") aiur_mut_type:75 : aiur_mut_type
syntax:75 (name := mutStxPtrTy) "&" aiur_mut_type:75 : aiur_mut_type
syntax (name := mutStxNamedTy) ident : aiur_mut_type
syntax (name := mutStxUnitTy) "(" ")" : aiur_mut_type
syntax (name := mutStxParenTy) "(" aiur_mut_type ")" : aiur_mut_type
syntax (name := mutStxTupleTy) "(" aiur_mut_type "," sepBy(aiur_mut_type, ",", ",", allowTrailingSep) ")" : aiur_mut_type

-- Patterns
syntax (name := mutStxLitPat) num : aiur_mut_pattern
syntax (name := mutStxWildPat) "_" : aiur_mut_pattern
syntax (name := mutStxBindPat) ident : aiur_mut_pattern
syntax (name := mutStxCtorPat) ident "::" ident : aiur_mut_pattern
syntax (name := mutStxCtorPatArgs) ident "::" ident "(" sepBy(aiur_mut_pattern, ",", ",", allowTrailingSep) ")" : aiur_mut_pattern
syntax (name := mutStxUnitPat) "(" ")" : aiur_mut_pattern
syntax (name := mutStxParenPat) "(" aiur_mut_pattern ")" : aiur_mut_pattern
syntax (name := mutStxTuplePat) "(" aiur_mut_pattern "," sepBy(aiur_mut_pattern, ",", ",", allowTrailingSep) ")" : aiur_mut_pattern

-- Expressions
syntax (name := mutStxUnitExpr) "(" ")" : aiur_mut_expr
syntax (name := mutStxTupleExpr) "(" aiur_mut_expr "," sepBy(aiur_mut_expr, ",", ",", allowTrailingSep) ")" : aiur_mut_expr
syntax:80 (name := mutStxProject) aiur_mut_expr:80 "." num : aiur_mut_expr
syntax:80 (name := mutStxProjectChain) aiur_mut_expr:80 "." scientific : aiur_mut_expr
syntax (name := mutStxLiteral) num : aiur_mut_expr
syntax (name := mutStxVar) ident : aiur_mut_expr
syntax (name := mutStxCtorExpr) ident "::" ident : aiur_mut_expr
syntax (name := mutStxCtorCall) ident "::" ident "(" sepBy(aiur_mut_expr, ",", ",", allowTrailingSep) ")" : aiur_mut_expr
syntax (name := mutStxParens) "(" aiur_mut_expr ")" : aiur_mut_expr
syntax (name := mutStxBlock) "{" (aiur_mut_body)? "}" : aiur_mut_expr
syntax (name := mutStxCall) ident "(" sepBy(aiur_mut_expr, ",", ",", allowTrailingSep) ")" : aiur_mut_expr
syntax (name := mutStxHint) ident "::<" aiur_mut_type Aiur.Frontend.closeAngle "(" aiur_mut_expr ")" : aiur_mut_expr
syntax (name := mutStxChannelHint) ident "::<" aiur_mut_type Aiur.Frontend.closeAngle "(" str "," aiur_mut_expr ")" : aiur_mut_expr
syntax (name := mutStxAssert) &"assert_eq!" "(" aiur_mut_expr "," aiur_mut_expr (atomic("," str))? (",")? ")" : aiur_mut_expr
syntax (name := mutStxConstrain) &"constrain_eq!" "(" aiur_mut_expr "," aiur_mut_expr (atomic("," str))? (",")? ")" : aiur_mut_expr
syntax:75 (name := mutStxDblAllocExpr) atomic("&&" &"mut") aiur_mut_expr:75 : aiur_mut_expr
syntax:75 (name := mutStxDblStoreExpr) "&&" aiur_mut_expr:75 : aiur_mut_expr
syntax:75 (name := mutStxAllocExpr) atomic("&" &"mut") aiur_mut_expr:75 : aiur_mut_expr
syntax:75 (name := mutStxStoreExpr) "&" aiur_mut_expr:75 : aiur_mut_expr
syntax:75 (name := mutStxLoadExpr) "*" aiur_mut_expr:75 : aiur_mut_expr
syntax:75 (name := mutStxNegExpr) "-" aiur_mut_expr:75 : aiur_mut_expr
syntax:70 (name := mutStxMulExpr) aiur_mut_expr:70 "*" aiur_mut_expr:71 : aiur_mut_expr
syntax:70 (name := mutStxDivExpr) aiur_mut_expr:70 "/" aiur_mut_expr:71 : aiur_mut_expr
syntax:65 (name := mutStxAddExpr) aiur_mut_expr:65 "+" aiur_mut_expr:66 : aiur_mut_expr
syntax:65 (name := mutStxSubExpr) aiur_mut_expr:65 "-" aiur_mut_expr:66 : aiur_mut_expr
syntax (name := mutStxArm) aiur_mut_pattern "=>" aiur_mut_body : aiur_mut_arm
syntax (name := mutStxMatch) "match" aiur_mut_expr "{" sepBy1(aiur_mut_arm, ",", ",", allowTrailingSep) "}" : aiur_mut_expr

-- Statement bodies (inside `{ ... }`, function bodies, and match arms)
syntax (name := mutStxBodyTail) aiur_mut_expr : aiur_mut_body
syntax (name := mutStxBodyEnd) aiur_mut_expr ";" : aiur_mut_body
syntax (name := mutStxBodySeq) aiur_mut_expr ";" aiur_mut_body : aiur_mut_body
syntax (name := mutStxBodyLetEnd) "let" aiur_mut_pattern "=" aiur_mut_expr ";" : aiur_mut_body
syntax (name := mutStxBodyLet) "let" aiur_mut_pattern "=" aiur_mut_expr ";" aiur_mut_body : aiur_mut_body

-- Declarations
syntax (name := mutStxParam) aiur_mut_pattern ":" aiur_mut_type : aiur_mut_param
syntax (name := mutStxPureFn) &"fn" ident "(" sepBy(aiur_mut_param, ",", ",", allowTrailingSep) ")"
  "->" aiur_mut_type "{" (aiur_mut_body)? "}" : aiur_mut_function
syntax (name := mutStxMutFn) &"mut" &"fn" ident "(" sepBy(aiur_mut_param, ",", ",", allowTrailingSep) ")"
  "->" aiur_mut_type "{" (aiur_mut_body)? "}" : aiur_mut_function
syntax (name := mutStxNullaryCtor) ident : aiur_mut_constructor
syntax (name := mutStxPayloadCtor) ident "(" sepBy(aiur_mut_type, ",", ",", allowTrailingSep) ")" : aiur_mut_constructor
syntax (name := mutStxEnumDef) &"enum" ident "{" sepBy(aiur_mut_constructor, ",", ",", allowTrailingSep) "}" : aiur_mut_enum
syntax (name := mutStxTableDef) &"table" ident ":" aiur_mut_type "{"
  sepBy(aiur_mut_expr, ",", ",", allowTrailingSep) "}" : aiur_mut_table
syntax (name := mutStxMapDef) &"map" ident "(" sepBy(aiur_mut_param, ",", ",", allowTrailingSep) ")"
  "->" aiur_mut_type "=" ident "=>" ident ";" : aiur_mut_map
syntax (name := mutStxTableDecl) aiur_mut_table : aiur_mut_decl
syntax (name := mutStxMapDecl) aiur_mut_map : aiur_mut_decl
syntax (name := mutStxFnDecl) aiur_mut_function : aiur_mut_decl
syntax (name := mutStxEnumDecl) aiur_mut_enum : aiur_mut_decl
syntax (name := mutStxProgram) (atomic(&"no_memo" ";"))? aiur_mut_decl* : aiur_mut_program

private def readMutIdent (stx : Syntax) : Except String String :=
  match stx.getId with
  | .str .anonymous name => .ok name
  | _ => .error "expected a simple identifier"

private def readMutTupleIndices (stx : Syntax) : Except String (List Nat) := do
  let some text := stx.isLit? scientificLitKind | throw "expected tuple indices"
  let parts := text.splitOn "."
  unless parts.length == 2 && parts.all fun p => !p.isEmpty && p.all Char.isDigit do
    throw s!"expected tuple indices, found '{text}'"
  return parts.filterMap String.toNat?

private partial def lowerMutType (stx : Syntax) : Except String MutTy := do
  let kind := stx.getKind
  if kind == `choice then
    if let some preferred := stx.getArgs.find? (fun a =>
        a.getKind == ``mutStxMutSliceTy || a.getKind == ``mutStxDblMutSliceTy ||
        a.getKind == ``mutStxMutPtrTy || a.getKind == ``mutStxDblMutPtrTy) then
      lowerMutType preferred
    else
      let mut error := "unsupported ambiguous type"
      for alternative in stx.getArgs do
        match lowerMutType alternative with
        | .ok ty => return ty
        | .error msg => error := msg
      throw error
  else if kind == ``mutStxDblMutSliceTy then
    return .ptr (.mutSlice (← lowerMutType stx[3]))
  else if kind == ``mutStxDblMutPtrTy then
    return .ptr (.mutPtr (← lowerMutType stx[2]))
  else if kind == ``mutStxDblPtrTy then
    return .ptr (.ptr (← lowerMutType stx[1]))
  else if kind == ``mutStxMutSliceTy then
    return .mutSlice (← lowerMutType stx[3])
  else if kind == ``mutStxMutPtrTy then
    return .mutPtr (← lowerMutType stx[2])
  else if kind == ``mutStxPtrTy then
    return .ptr (← lowerMutType stx[1])
  else if kind == ``mutStxNamedTy then
    if stx[0].getId == `Field then return .field
    else return .enum (← readMutIdent stx[0])
  else if kind == ``mutStxUnitTy then
    return .tuple []
  else if kind == ``mutStxParenTy then
    lowerMutType stx[1]
  else if kind == ``mutStxTupleTy then
    return .tuple ((← lowerMutType stx[1]) :: (← stx[3].getSepArgs.toList.mapM lowerMutType))
  else
    throw s!"expected a Mutable Aiur type, got {kind}"

private partial def lowerMutPattern (stx : Syntax) : Except String (MutPattern Nat) := do
  let kind := stx.getKind
  if kind == `choice then
    let mut error := "unsupported ambiguous pattern"
    for alternative in stx.getArgs do
      match lowerMutPattern alternative with
      | .ok pat => return pat
      | .error msg => error := msg
    throw error
  else if kind == ``mutStxLitPat then
    let some value := stx[0].isNatLit? | throw "expected a natural-number pattern"
    return .literal value
  else if kind == ``mutStxWildPat then
    return .wildcard
  else if kind == ``mutStxBindPat then
    return .bind (← readMutIdent stx[0])
  else if kind == ``mutStxCtorPat then
    return .construct (← readMutIdent stx[0]) (← readMutIdent stx[2]) []
  else if kind == ``mutStxCtorPatArgs then
    return .construct (← readMutIdent stx[0]) (← readMutIdent stx[2])
      (← stx[4].getSepArgs.toList.mapM lowerMutPattern)
  else if kind == ``mutStxUnitPat then
    return .tuple []
  else if kind == ``mutStxParenPat then
    lowerMutPattern stx[1]
  else if kind == ``mutStxTuplePat then
    return .tuple ((← lowerMutPattern stx[1]) :: (← stx[3].getSepArgs.toList.mapM lowerMutPattern))
  else
    throw s!"expected a Mutable Aiur pattern, got {kind}"

mutual
  private partial def lowerMutBody (stx : Syntax) : Except String (MutExpr Nat) := do
    let kind := stx.getKind
    if kind == `choice then
      let selected := (stx.getArgs.find? fun c =>
        c.getKind == ``mutStxBodyLet || c.getKind == ``mutStxBodyLetEnd).orElse fun _ =>
          stx.getArgs.find? (·.getKind == ``mutStxBodySeq)
      lowerMutBody (selected.getD stx[0])
    else if kind == ``mutStxBodyTail then
      lowerMutExpr stx[0]
    else if kind == ``mutStxBodyEnd then
      return .letValue .wildcard (← lowerMutExpr stx[0]) (.tuple [])
    else if kind == ``mutStxBodySeq then
      return .letValue .wildcard (← lowerMutExpr stx[0]) (← lowerMutBody stx[2])
    else if kind == ``mutStxBodyLetEnd then
      return .letValue (← lowerMutPattern stx[1]) (← lowerMutExpr stx[3]) (.tuple [])
    else if kind == ``mutStxBodyLet then
      return .letValue (← lowerMutPattern stx[1]) (← lowerMutExpr stx[3]) (← lowerMutBody stx[5])
    else
      throw s!"unsupported statement body syntax: {kind}"

  private partial def lowerMutExpr (stx : Syntax) : Except String (MutExpr Nat) := do
    let kind := stx.getKind
    if kind == `choice then
      if let some preferred := stx.getArgs.find? (fun a =>
          a.getKind == ``mutStxAllocExpr || a.getKind == ``mutStxDblAllocExpr) then
        lowerMutExpr preferred
      else
        let mut error := "unsupported ambiguous expression"
        for alternative in stx.getArgs do
          match lowerMutExpr alternative with
          | .ok expr => return expr
          | .error msg => error := msg
        throw error
    else if kind == ``mutStxLiteral then
      let some value := stx[0].isNatLit? | throw "expected a natural-number literal"
      return .literal value
    else if kind == ``mutStxCtorExpr then
      return .construct (← readMutIdent stx[0]) (← readMutIdent stx[2]) []
    else if kind == ``mutStxCtorCall then
      return .construct (← readMutIdent stx[0]) (← readMutIdent stx[2])
        (← stx[4].getSepArgs.toList.mapM lowerMutExpr)
    else if kind == ``mutStxUnitExpr then
      return .tuple []
    else if kind == ``mutStxTupleExpr then
      return .tuple ((← lowerMutExpr stx[1]) :: (← stx[3].getSepArgs.toList.mapM lowerMutExpr))
    else if kind == ``mutStxProject then
      let some index := stx[2].isNatLit? | throw "expected a tuple index"
      return .project (← lowerMutExpr stx[0]) index
    else if kind == ``mutStxProjectChain then
      return (← readMutTupleIndices stx[2]).foldl .project (← lowerMutExpr stx[0])
    else if kind == ``mutStxVar then
      return .var (← readMutIdent stx[0])
    else if kind == ``mutStxParens then
      lowerMutExpr stx[1]
    else if kind == ``mutStxBlock then
      if stx[1].getArgs.isEmpty then return .tuple [] else lowerMutBody stx[1][0]
    else if kind == ``mutStxDblAllocExpr then
      return .store (.alloc (← lowerMutExpr stx[2]))
    else if kind == ``mutStxDblStoreExpr then
      return .store (.store (← lowerMutExpr stx[1]))
    else if kind == ``mutStxAllocExpr then
      return .alloc (← lowerMutExpr stx[2])
    else if kind == ``mutStxStoreExpr then
      return .store (← lowerMutExpr stx[1])
    else if kind == ``mutStxLoadExpr then
      return .load (← lowerMutExpr stx[1])
    else if kind == ``mutStxChannelHint then
      if (← readMutIdent stx[0]) != "hint" then throw "only hint supports a channel"
      return .hint (← lowerMutType stx[2]) (← lowerMutExpr stx[7]) (stx[5].isStrLit?.getD "")
    else if kind == ``mutStxHint then
      if (← readMutIdent stx[0]) != "hint" then throw "only hint supports an explicit result type"
      return .hint (← lowerMutType stx[2]) (← lowerMutExpr stx[5])
    else if kind == ``mutStxAssert || kind == ``mutStxConstrain then
      let message := if stx[5].getArgs.isEmpty then none else stx[5][1].isStrLit?
      return .assertEq ⟨message, kind == ``mutStxAssert⟩
        (← lowerMutExpr stx[2]) (← lowerMutExpr stx[4])
    else if kind == ``mutStxNegExpr then
      return .neg (← lowerMutExpr stx[1])
    else if kind == ``mutStxAddExpr || kind == ``mutStxSubExpr ||
        kind == ``mutStxMulExpr || kind == ``mutStxDivExpr then
      let op := if kind == ``mutStxAddExpr then Aiur.BinOp.add
        else if kind == ``mutStxSubExpr then .sub
        else if kind == ``mutStxMulExpr then .mul
        else .div
      return .binary op (← lowerMutExpr stx[0]) (← lowerMutExpr stx[2])
    else if kind == ``mutStxCall then
      let name ← readMutIdent stx[0]
      let args ← stx[2].getSepArgs.toList.mapM lowerMutExpr
      match name with
      | "alloc" =>
          match args with
          | [val] => return .alloc val
          | _ => throw "alloc expects 1 argument"
      | "read" =>
          match args with
          | [ptr] => return .read ptr
          | _ => throw "read expects 1 mutable pointer argument"
      | "write" =>
          match args with
          | [ptr, val] => return .write ptr val
          | _ => throw "write expects 2 arguments (pointer, value)"
      | "ptr_eq" =>
          match args with
          | [left, right] => return .ptrEq left right
          | _ => throw "ptr_eq expects 2 pointer arguments"
      | "mut_ptr_eq" =>
          match args with
          | [left, right] => return .mutPtrEq left right
          | _ => throw "mut_ptr_eq expects 2 mutable pointer arguments"
      | "alloc_slice" =>
          match args with
          | [init, len] => return .allocSlice init len
          | _ => throw "alloc_slice expects 2 arguments (init, len)"
      | "slice_len" =>
          match args with
          | [slice] => return .sliceLen slice
          | _ => throw "slice_len expects 1 mutable slice argument"
      | "slice_read" =>
          match args with
          | [slice, index] => return .sliceRead slice index
          | _ => throw "slice_read expects 2 arguments (slice, index)"
      | "slice_write" =>
          match args with
          | [slice, index, value] => return .sliceWrite slice index value
          | _ => throw "slice_write expects 3 arguments (slice, index, value)"
      | "slice_sub" =>
          match args with
          | [slice, start, len] => return .sliceSub slice start len
          | _ => throw "slice_sub expects 3 arguments (slice, start, len)"
      | "hint" =>
          throw "hint requires an explicit result type: hint::<T>(...)"
      | _ => return .call name args
    else if kind == ``mutStxMatch then
      let scrutinee ← lowerMutExpr stx[1]
      let arms ← stx[3].getSepArgs.toList.mapM fun arm => do
        return (← lowerMutPattern arm[0], ← lowerMutBody arm[2])
      return .matchValue scrutinee arms
    else
      throw s!"unsupported expression syntax: {kind}"
end

private def lowerMutEnum (stx : Syntax) : Except String MutEnumDecl := do
  let name ← readMutIdent stx[1]
  let constructors ← stx[3].getSepArgs.toList.mapM fun ctor => do
    let fields ← if ctor.getKind == ``mutStxPayloadCtor then
      ctor[2].getSepArgs.toList.mapM lowerMutType
      else pure []
    return { name := ← readMutIdent ctor[0], fields : MutConstructorDecl }
  return { name, constructors }

private def reservedMutBuiltins : List String :=
  ["hint", "alloc", "read", "write", "ptr_eq", "mut_ptr_eq",
   "alloc_slice", "slice_len", "slice_read", "slice_write", "slice_sub"]

private partial def lowerMutFunction (decls : MutDeclarations) (stx : Syntax) :
    Except String (MutFunction Nat) := do
  if stx.getKind == `choice then
    let mut error := "unsupported ambiguous function"
    for alternative in stx.getArgs do
      match lowerMutFunction decls alternative with
      | .ok defn => return defn
      | .error msg => error := msg
    throw error
  let kind := stx.getKind
  let isMutable := kind == ``mutStxMutFn
  let offset := if isMutable then 1 else 0
  let name ← readMutIdent stx[1 + offset]
  if reservedMutBuiltins.contains name then
    throw s!"'{name}' is a reserved Mutable Aiur built-in and cannot name a function"
  let mut params := []
  let mut destructuring := []
  let mut names := []
  for (param, index) in stx[3 + offset].getSepArgs.toList.zipIdx do
    let pattern ← lowerMutPattern param[0]
    let type ← lowerMutType param[2]
    if !pattern.irrefutable decls then
      throw s!"parameter patterns must be irrefutable in function '{name}'"
    let bindings ← (checkPattern decls name pattern type).mapError toString
    names := names ++ bindings.map Prod.fst
    match pattern with
    | .bind key => params := params ++ [(key, type)]
    | _ =>
        let key := s!"$arg{index}"
        params := params ++ [(key, type)]
        destructuring := destructuring ++ [(pattern, key)]
  if let some duplicate := findDuplicate names [] then
    throw s!"duplicate parameter '{duplicate}' in function '{name}'"
  let bodyOpt := stx[8 + offset]
  let body ← if bodyOpt.getArgs.isEmpty then pure (.tuple []) else lowerMutBody bodyOpt[0]
  return {
    name
    params
    result := ← lowerMutType stx[6 + offset]
    body := destructuring.foldr (fun (pattern, key) b => .letValue pattern (.var key) b) body
    isMutable
  }

private def mutConstantOfExpr : MutExpr Nat → Except String (MutConstant Nat)
  | .literal value => pure (.field value)
  | .tuple items => (.tuple ·) <$> items.mapM mutConstantOfExpr
  | .construct name ctor args => (.construct name ctor ·) <$> args.mapM mutConstantOfExpr
  | _ => throw "table rows must be constant literals, tuples, or enum constructors; pointers are forbidden"
termination_by expr => sizeOf expr

private def lowerMutTable (stx : Syntax) : Except String (MutTable Nat) := do
  return {
    name := ← readMutIdent stx[1]
    rowType := ← lowerMutType stx[3]
    rows := ← stx[5].getSepArgs.toList.mapM fun row => do mutConstantOfExpr (← lowerMutExpr row)
  }

private partial def lowerMutMap (stx : Syntax) : Except String MutMapDecl := do
  if stx.getKind == `choice then
    let mut error := "unsupported ambiguous map"
    for alternative in stx.getArgs do
      match lowerMutMap alternative with
      | .ok decl => return decl
      | .error msg => error := msg
    throw error
  let params ← stx[3].getSepArgs.toList.mapM fun param => do
    let .bind name ← lowerMutPattern param[0] | throw "map parameters must be named bindings"
    return (name, ← lowerMutType param[2])
  return {
    name := ← readMutIdent stx[1]
    params
    result := ← lowerMutType stx[6]
    input := ← readMutIdent stx[8]
    output := ← readMutIdent stx[10]
  }

private inductive MutLexMode where
  | code
  | line
  | comment (depth : Nat)
  | string (escaped : Bool)

private def prepareMutChars : List Char → MutLexMode → List Char → Except String (List Char)
  | [], .comment _, _ => .error "unterminated block comment"
  | [], .string _, _ => .error "unterminated string literal"
  | [], _, acc => .ok acc.reverse
  | c :: rest, .string escaped, acc =>
      let mode := if escaped then MutLexMode.string false
        else if c == '\\' then .string true
        else if c == '"' then .code
        else .string false
      prepareMutChars rest mode (c :: acc)
  | c :: rest, .line, acc =>
      if c == '\n' then prepareMutChars rest .code (c :: acc)
      else prepareMutChars rest .line (' ' :: acc)
  | '/' :: '*' :: rest, .comment depth, acc =>
      prepareMutChars rest (.comment (depth + 1)) (' ' :: ' ' :: acc)
  | '*' :: '/' :: rest, .comment depth, acc =>
      prepareMutChars rest (if depth == 1 then .code else .comment (depth - 1)) (' ' :: ' ' :: acc)
  | c :: rest, .comment depth, acc =>
      prepareMutChars rest (.comment depth) ((if c == '\n' then c else ' ') :: acc)
  | '/' :: '/' :: rest, .code, acc => prepareMutChars rest .line (' ' :: ' ' :: acc)
  | '/' :: '*' :: rest, .code, acc => prepareMutChars rest (.comment 1) (' ' :: ' ' :: acc)
  | '"' :: rest, .code, acc => prepareMutChars rest (.string false) ('"' :: acc)
  | c :: rest, .code, acc =>
      if c == '.' then prepareMutChars rest .code (' ' :: '.' :: ' ' :: acc)
      else
        let c := if c == '\t' || c == '\r' then ' ' else c
        if c == '>' || c == '&' || c == '*' || ((c == '-' || c == '/') && rest.head? == some '-') then
          prepareMutChars rest .code (' ' :: c :: acc)
        else
          prepareMutChars rest .code (c :: acc)

/-- Mask Rust-style comments and normalize operator/projection spacing while leaving
diagnostic string literals untouched. -/
def prepareMutSource (source : String) : Except String String :=
  String.ofList <$> prepareMutChars source.toList .code []

/-- Lower a parsed `aiur_mut_program` syntax tree without running `typecheck`. -/
def lowerMutProgramSyntax (stx : Syntax) : Except String (MutProgram Nat) := do
  let noMemoize := !stx[0].getArgs.isEmpty
  let declarations := stx[1].getArgs.toList
  let enums ← (declarations.filter (·.getKind == ``mutStxEnumDecl)).mapM (fun d => lowerMutEnum d[0])
  (checkMutDeclarations enums).mapError toString
  return {
    functions := ← (declarations.filter (·.getKind == ``mutStxFnDecl)).mapM (fun d => lowerMutFunction enums d[0])
    enums
    tables := ← (declarations.filter (·.getKind == ``mutStxTableDecl)).mapM (fun d => lowerMutTable d[0])
    maps := ← (declarations.filter (·.getKind == ``mutStxMapDecl)).mapM (fun d => lowerMutMap d[0])
    noMemoize
  }

/-- Lower and typecheck a parsed `aiur_mut_program` syntax tree. -/
def ofMutSyntax (stx : Syntax) : Except String (MutProgram Nat) := do
  let program ← lowerMutProgramSyntax stx
  match typecheck program with
  | .error error => throw (toString error)
  | .ok () => pure program

/-- Parse a Mutable Aiur source string without running `typecheck`. -/
def parseMutString (env : Environment) (source : String) : Except String (MutProgram Nat) := do
  let prepared ← prepareMutSource source
  let stx ← Parser.runParserCategory env `aiur_mut_program prepared "<aiur_mut>"
  lowerMutProgramSyntax stx

/-- Parse and typecheck a Mutable Aiur source string into a `MutProgram Nat`. -/
def ofMutString (env : Environment) (source : String) : Except String (MutProgram Nat) := do
  let program ← parseMutString env source
  match typecheck program with
  | .error error => throw (toString error)
  | .ok () => pure program

private def quoteMutList (type : Lean.Expr) (values : List Lean.Expr) : Lean.Expr :=
  values.foldr (fun value tail => mkApp3 (mkConst ``List.cons [0]) type value tail)
    (mkApp (mkConst ``List.nil [0]) type)

private def mutNatType : Lean.Expr := mkConst ``Nat
private def mutExprType : Lean.Expr := mkApp (mkConst ``MutExpr) mutNatType
private def mutPatternType : Lean.Expr := mkApp (mkConst ``MutPattern) mutNatType

private def quoteMutOp : Aiur.BinOp → Lean.Expr
  | .add => mkConst ``Aiur.BinOp.add
  | .sub => mkConst ``Aiur.BinOp.sub
  | .mul => mkConst ``Aiur.BinOp.mul
  | .div => mkConst ``Aiur.BinOp.div

private def quoteMutTy : MutTy → Lean.Expr
  | .field => mkConst ``MutTy.field
  | .enum name => mkApp (mkConst ``MutTy.enum) (toExpr name)
  | .ptr target => mkApp (mkConst ``MutTy.ptr) (quoteMutTy target)
  | .mutPtr target => mkApp (mkConst ``MutTy.mutPtr) (quoteMutTy target)
  | .mutSlice target => mkApp (mkConst ``MutTy.mutSlice) (quoteMutTy target)
  | .tuple items => mkApp (mkConst ``MutTy.tuple) (quoteMutList (mkConst ``MutTy) (items.map quoteMutTy))

private def quoteMutPattern : MutPattern Nat → Lean.Expr
  | .literal value => mkApp2 (mkConst ``MutPattern.literal) mutNatType (toExpr value)
  | .wildcard => mkApp (mkConst ``MutPattern.wildcard) mutNatType
  | .bind name => mkApp2 (mkConst ``MutPattern.bind) mutNatType (toExpr name)
  | .tuple items => mkApp2 (mkConst ``MutPattern.tuple) mutNatType
      (quoteMutList mutPatternType (items.map quoteMutPattern))
  | .construct name ctor args => mkApp4 (mkConst ``MutPattern.construct) mutNatType
      (toExpr name) (toExpr ctor) (quoteMutList mutPatternType (args.map quoteMutPattern))

private def quoteMutExpr : MutExpr Nat → Lean.Expr
  | .literal value => mkApp2 (mkConst ``MutExpr.literal) mutNatType (toExpr value)
  | .var name => mkApp2 (mkConst ``MutExpr.var) mutNatType (toExpr name)
  | .tuple items => mkApp2 (mkConst ``MutExpr.tuple) mutNatType
      (quoteMutList mutExprType (items.map quoteMutExpr))
  | .construct name ctor args => mkApp4 (mkConst ``MutExpr.construct) mutNatType
      (toExpr name) (toExpr ctor) (quoteMutList mutExprType (args.map quoteMutExpr))
  | .project value index => mkApp3 (mkConst ``MutExpr.project) mutNatType
      (quoteMutExpr value) (toExpr index)
  | .letValue pattern value body => mkApp4 (mkConst ``MutExpr.letValue) mutNatType
      (quoteMutPattern pattern) (quoteMutExpr value) (quoteMutExpr body)
  | .store value => mkApp2 (mkConst ``MutExpr.store) mutNatType (quoteMutExpr value)
  | .load pointer => mkApp2 (mkConst ``MutExpr.load) mutNatType (quoteMutExpr pointer)
  | .alloc value => mkApp2 (mkConst ``MutExpr.alloc) mutNatType (quoteMutExpr value)
  | .read pointer => mkApp2 (mkConst ``MutExpr.read) mutNatType (quoteMutExpr pointer)
  | .write pointer value => mkApp3 (mkConst ``MutExpr.write) mutNatType
      (quoteMutExpr pointer) (quoteMutExpr value)
  | .allocSlice init len => mkApp3 (mkConst ``MutExpr.allocSlice) mutNatType
      (quoteMutExpr init) (quoteMutExpr len)
  | .sliceLen slice => mkApp2 (mkConst ``MutExpr.sliceLen) mutNatType (quoteMutExpr slice)
  | .sliceRead slice index => mkApp3 (mkConst ``MutExpr.sliceRead) mutNatType
      (quoteMutExpr slice) (quoteMutExpr index)
  | .sliceWrite slice index value => mkApp4 (mkConst ``MutExpr.sliceWrite) mutNatType
      (quoteMutExpr slice) (quoteMutExpr index) (quoteMutExpr value)
  | .sliceSub slice start len => mkApp4 (mkConst ``MutExpr.sliceSub) mutNatType
      (quoteMutExpr slice) (quoteMutExpr start) (quoteMutExpr len)
  | .hint type key channel => mkApp4 (mkConst ``MutExpr.hint) mutNatType
      (quoteMutTy type) (quoteMutExpr key) (toExpr channel)
  | .neg value => mkApp2 (mkConst ``MutExpr.neg) mutNatType (quoteMutExpr value)
  | .binary op left right => mkApp4 (mkConst ``MutExpr.binary) mutNatType
      (quoteMutOp op) (quoteMutExpr left) (quoteMutExpr right)
  | .assertEq assertion left right =>
      let metadata := mkApp2 (mkConst ``Aiur.Assertion.mk)
        (toExpr assertion.message) (toExpr assertion.runtimeCheck)
      mkApp4 (mkConst ``MutExpr.assertEq) mutNatType metadata (quoteMutExpr left) (quoteMutExpr right)
  | .ptrEq left right => mkApp3 (mkConst ``MutExpr.ptrEq) mutNatType
      (quoteMutExpr left) (quoteMutExpr right)
  | .mutPtrEq left right => mkApp3 (mkConst ``MutExpr.mutPtrEq) mutNatType
      (quoteMutExpr left) (quoteMutExpr right)
  | .call name args => mkApp3 (mkConst ``MutExpr.call) mutNatType
      (toExpr name) (quoteMutList mutExprType (args.map quoteMutExpr))
  | .matchValue scrutinee arms =>
      let armType := mkApp2 (mkConst ``Prod [0, 0]) mutPatternType mutExprType
      let quotedArms := arms.map fun arm =>
        mkApp4 (mkConst ``Prod.mk [0, 0]) mutPatternType mutExprType
          (quoteMutPattern arm.1) (quoteMutExpr arm.2)
      mkApp3 (mkConst ``MutExpr.matchValue) mutNatType
        (quoteMutExpr scrutinee) (quoteMutList armType quotedArms)
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm
        simp_all only [Prod.mk.sizeOf_spec]
        omega

private def quoteMutFunction (defn : MutFunction Nat) : Lean.Expr :=
  let paramType := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``MutTy)
  let params := defn.params.map fun (name, type) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) (mkConst ``MutTy) (toExpr name) (quoteMutTy type)
  mkApp6 (mkConst ``MutFunction.mk) mutNatType (toExpr defn.name) (quoteMutList paramType params)
    (quoteMutTy defn.result) (quoteMutExpr defn.body) (toExpr defn.isMutable)

private def quoteMutEnum (decl : MutEnumDecl) : Lean.Expr :=
  let constructors := decl.constructors.map fun ctor =>
    mkApp2 (mkConst ``MutConstructorDecl.mk) (toExpr ctor.name)
      (quoteMutList (mkConst ``MutTy) (ctor.fields.map quoteMutTy))
  mkApp2 (mkConst ``MutEnumDecl.mk) (toExpr decl.name)
    (quoteMutList (mkConst ``MutConstructorDecl) constructors)

private def quoteMutConstant : MutConstant Nat → Lean.Expr
  | .field value => mkApp3 (mkConst ``MutValue.field) mutNatType (mkConst ``Empty) (toExpr value)
  | .tuple items => mkApp3 (mkConst ``MutValue.tuple) mutNatType (mkConst ``Empty)
      (quoteMutList (mkApp2 (mkConst ``MutValue) mutNatType (mkConst ``Empty))
        (items.map quoteMutConstant))
  | .construct name ctor args => mkApp5 (mkConst ``MutValue.construct) mutNatType (mkConst ``Empty)
      (toExpr name) (toExpr ctor)
      (quoteMutList (mkApp2 (mkConst ``MutValue) mutNatType (mkConst ``Empty))
        (args.map quoteMutConstant))
  | .ptr _ address => nomatch address
  | .mutPtr _ address => nomatch address
  | .mutSlice _ base _ => nomatch base
termination_by value => sizeOf value

private def quoteMutTable (trace : MutTable Nat) : Lean.Expr :=
  mkApp4 (mkConst ``MutTable.mk) mutNatType (toExpr trace.name) (quoteMutTy trace.rowType)
    (quoteMutList (mkApp (mkConst ``MutConstant) mutNatType) (trace.rows.map quoteMutConstant))

private def quoteMutMap (defn : MutMapDecl) : Lean.Expr :=
  let paramType := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``MutTy)
  let params := defn.params.map fun (name, type) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) (mkConst ``MutTy) (toExpr name) (quoteMutTy type)
  mkApp5 (mkConst ``MutMapDecl.mk) (toExpr defn.name) (quoteMutList paramType params)
    (quoteMutTy defn.result) (toExpr defn.input) (toExpr defn.output)

private def quoteMutProgram (program : MutProgram Nat) : Lean.Expr :=
  mkApp6 (mkConst ``MutProgram.mk) mutNatType
    (quoteMutList (mkApp (mkConst ``MutFunction) mutNatType) (program.functions.map quoteMutFunction))
    (quoteMutList (mkConst ``MutEnumDecl) (program.enums.map quoteMutEnum))
    (quoteMutList (mkApp (mkConst ``MutTable) mutNatType) (program.tables.map quoteMutTable))
    (quoteMutList (mkConst ``MutMapDecl) (program.maps.map quoteMutMap))
    (toExpr program.noMemoize)

/-- Elaborate an embedded Mutable Aiur program `aiur_mut⟦ ... ⟧` directly to a checked `MutProgram Nat`. -/
elab (name := aiurMutEmbedded) "aiur_mut⟦" prog:aiur_mut_program "⟧" : term => do
  match ofMutSyntax prog with
  | .error error => throwErrorAt prog "{error}"
  | .ok program => return quoteMutProgram program

/-- Elaborate a Mutable Aiur source string `aiur_mut% "..."` directly to a checked `MutProgram Nat`. -/
elab (name := aiurMutTerm) "aiur_mut% " source:str : term => do
  match ofMutString (← getEnv) source.getString with
  | .error error => throwErrorAt source "{error}"
  | .ok program => return quoteMutProgram program

/-! ### Frontend Sanity Checks -/

private def sampleCounterSwap : MutProgram Nat := aiur_mut⟦
  enum Step {
    Inc,
    Add(Field)
  }

  fn pure_add(x: Field, y: Field) -> Field {
    x + y
  }

  mut fn swap(a: &mut Field, b: &mut Field) -> () {
    let va = read(a);
    let vb = read(b);
    write(a, vb);
    write(b, va);
  }

  mut fn bump(p: &mut Field, s: Step) -> Field {
    let cur = read(p);
    let next = match s {
      Step::Inc => pure_add(cur, 1),
      Step::Add(d) => pure_add(cur, d)
    };
    write(p, next);
    read(p)
  }

  mut fn counter_swap(x: Field, y: Field) -> (Field, Field) {
    let a = alloc(x);
    let b = &mut y;
    assert_eq!(mut_ptr_eq(a, a), 1, "same cell");
    assert_eq!(mut_ptr_eq(a, b), 0, "distinct cells");
    swap(a, b);
    let r = bump(a, Step::Add(5));
    (r, read(b))
  }
⟧

private def sampleCounterSwapStr : MutProgram Nat := aiur_mut% "
  // Embedded string parser covers comments, enums, pure & mutable functions, and RAM ops.
  enum Step {
    Inc,
    Add(Field)
  }

  fn pure_add(x: Field, y: Field) -> Field {
    x + y
  }

  mut fn swap(a: &mut Field, b: &mut Field) -> () {
    let va = read(a);
    let vb = read(b);
    write(a, vb);
    write(b, va);
  }

  mut fn bump(p: &mut Field, s: Step) -> Field {
    let cur = read(p);
    let next = match s {
      Step::Inc => pure_add(cur, 1),
      Step::Add(d) => pure_add(cur, d)
    };
    write(p, next);
    read(p)
  }

  mut fn counter_swap(x: Field, y: Field) -> (Field, Field) {
    let a = alloc(x);
    let b = &mut y;
    assert_eq!(mut_ptr_eq(a, a), 1, \"same cell\");
    assert_eq!(mut_ptr_eq(a, b), 0, \"distinct cells\");
    swap(a, b);
    let r = bump(a, Step::Add(5));
    (r, read(b))
  }
"

example : sampleCounterSwap = sampleCounterSwapStr := rfl

private def sampleProg (F : Type) [Field F] : MutProgram F :=
  sampleCounterSwap.toField F

private theorem sampleProg_typecheck [Field F] [DecidableEq F] :
    typecheck (sampleProg F) = .ok () := by
  simp [sampleProg, sampleCounterSwap, MutProgram.toField, MutProgram.map, MutFunction.map,
    MutExpr.map, MutPattern.map, typecheck, checkMutDeclarations, checkMutEnum,
    Aiur.duplicateName, MutDeclarations.layout, MutDeclarations.expand, MutTy.checkNames,
    MutTy.layoutWith, MutDeclarations.findEnum?, findDuplicate, checkTables, checkFunction,
    inferType, inferTypes, checkPattern, patternTypes, patternTypesList, checkArms,
    requireType, requirePointerFree, MutTy.pointerFree, MutLayout.pointerFree,
    MutProgram.findSignature?, MutProgram.findFunction?, MutDeclarations.findConstructor?,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem sampleProg_checkEntry [Field F] :
    checkEntry (sampleProg F) "counter_swap" = .ok () := by
  simp [sampleProg, sampleCounterSwap, MutProgram.toField, MutProgram.map, MutFunction.map,
    checkEntry, checkEntryTypes, MutProgram.findSignature?, MutProgram.findFunction?,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand, MutTy.checkNames,
    MutTy.layoutWith, MutLayout.pointerFree, bind, Except.bind, pure, Except.pure]

private theorem sampleProg_enums [Field F] :
    (sampleProg F).enums =
      [{ name := "Step", constructors := [{ name := "Inc", fields := [] }, { name := "Add", fields := [.field] }] }] :=
  rfl

private theorem sampleProg_find_pure_add [Field F] :
    (sampleProg F).findFunction? "pure_add" =
      some { name := "pure_add", params := [("x", .field), ("y", .field)], result := .field,
             body := .binary .add (.var "x") (.var "y"), isMutable := false } := by
  simp [sampleProg, sampleCounterSwap, MutProgram.toField, MutProgram.map, MutFunction.map,
    MutExpr.map, MutProgram.findFunction?]

private theorem sampleProg_find_swap [Field F] :
    (sampleProg F).findFunction? "swap" =
      some { name := "swap", params := [("a", .mutPtr .field), ("b", .mutPtr .field)],
             result := .tuple [],
             body := .letValue (.bind "va") (.read (.var "a"))
               (.letValue (.bind "vb") (.read (.var "b"))
                 (.letValue .wildcard (.write (.var "a") (.var "vb"))
                   (.letValue .wildcard (.write (.var "b") (.var "va")) (.tuple [])))),
             isMutable := true } := by
  simp [sampleProg, sampleCounterSwap, MutProgram.toField, MutProgram.map, MutFunction.map,
    MutExpr.map, MutPattern.map, MutProgram.findFunction?]

private theorem sampleProg_find_bump [Field F] :
    (sampleProg F).findFunction? "bump" =
      some { name := "bump", params := [("p", .mutPtr .field), ("s", .enum "Step")],
             result := .field,
             body := .letValue (.bind "cur") (.read (.var "p"))
               (.letValue (.bind "next")
                 (.matchValue (.var "s")
                   [(.construct "Step" "Inc" [], .call "pure_add" [.var "cur", .literal 1]),
                    (.construct "Step" "Add" [.bind "d"], .call "pure_add" [.var "cur", .var "d"])])
                 (.letValue .wildcard (.write (.var "p") (.var "next")) (.read (.var "p")))),
             isMutable := true } := by
  simp [sampleProg, sampleCounterSwap, MutProgram.toField, MutProgram.map, MutFunction.map,
    MutExpr.map, MutPattern.map, MutProgram.findFunction?]

private theorem sampleProg_find_counter_swap [Field F] :
    (sampleProg F).findFunction? "counter_swap" =
      some { name := "counter_swap", params := [("x", .field), ("y", .field)],
             result := .tuple [.field, .field],
             body := .letValue (.bind "a") (.alloc (.var "x"))
               (.letValue (.bind "b") (.alloc (.var "y"))
                 (.letValue .wildcard
                   (.assertEq ⟨some "same cell", true⟩ (.mutPtrEq (.var "a") (.var "a")) (.literal 1))
                   (.letValue .wildcard
                     (.assertEq ⟨some "distinct cells", true⟩ (.mutPtrEq (.var "a") (.var "b")) (.literal 0))
                     (.letValue .wildcard (.call "swap" [.var "a", .var "b"])
                       (.letValue (.bind "r") (.call "bump" [.var "a", .construct "Step" "Add" [.literal 5]])
                         (.tuple [.var "r", .read (.var "b")])))))),
             isMutable := true } := by
  simp [sampleProg, sampleCounterSwap, MutProgram.toField, MutProgram.map, MutFunction.map,
    MutExpr.map, MutPattern.map, MutProgram.findFunction?]

private theorem evalExprWith_let [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {pat : MutPattern F} {val body : MutExpr F} {s s1 : MutStore F}
    {v : MutSourceValue F} {bs : MutEnvironment F Nat}
    (hval : evalExprWith p h natDec locals fuel val s = .ok (v, s1))
    (hpat : pat.bindings v = some bs) :
    evalExprWith p h natDec locals (fuel + 1) (.letValue pat val body) s =
      evalExprWith p h natDec (bs ++ locals) fuel body s1 := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, hval, hpat]

private theorem evalExprWith_var [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {name k : String} {v : MutSourceValue F} {s : MutStore F}
    (hfind : locals.find? (·.1 == name) = some (k, v)) :
    evalExprWith p h natDec locals (fuel + 1) (.var name) s = .ok (v, s) := by
  simp only [evalExprWith, hfind, pure, StateT.pure, Except.pure]

private theorem evalExprWith_literal [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {c : F} {s : MutStore F} :
    evalExprWith p h natDec locals (fuel + 1) (.literal c) s = .ok (.field c, s) := rfl

private theorem evalExprWith_unit [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {s : MutStore F} :
    evalExprWith p h natDec locals (fuel + 1) (.tuple []) s = .ok (.tuple [], s) := rfl

private theorem evalExprWith_alloc [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {e : MutExpr F} {s : MutStore F} {v : MutSourceValue F} {ty : MutTy}
    {heap : MutHeap F} {ram : MutRam F}
    (he : evalExprWith p h natDec locals fuel e s = .ok (v, (heap, ram)))
    (ht : v.type = ty) :
    evalExprWith p h natDec locals (fuel + 1) (.alloc e) s =
      .ok (.mutPtr ty ram.length, (heap, ram ++ [v])) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, he]
  rw [← ht]
  rfl

private theorem evalExprWith_read [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {e : MutExpr F} {s : MutStore F} {ptr v : MutSourceValue F}
    {heap : MutHeap F} {ram : MutRam F}
    (he : evalExprWith p h natDec locals fuel e s = .ok (ptr, (heap, ram)))
    (hr : readRam ram ptr = .ok v) :
    evalExprWith p h natDec locals (fuel + 1) (.read e) s = .ok (v, (heap, ram)) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, he]
  have hget : (get : MutEvaluation F (MutStore F)) (heap, ram) = .ok ((heap, ram), (heap, ram)) := rfl
  rw [hget]; simp only []; rw [hr]; rfl

private theorem evalExprWith_write [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {pe ve : MutExpr F} {s s1 : MutStore F} {ptr v : MutSourceValue F}
    {heap : MutHeap F} {ram ram' : MutRam F}
    (hp : evalExprWith p h natDec locals fuel pe s = .ok (ptr, s1))
    (hv : evalExprWith p h natDec locals fuel ve s1 = .ok (v, (heap, ram)))
    (hw : writeRam ram ptr v = .ok ram') :
    evalExprWith p h natDec locals (fuel + 1) (.write pe ve) s = .ok (.tuple [], (heap, ram')) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, hp, hv]
  have hget : (get : MutEvaluation F (MutStore F)) (heap, ram) = .ok ((heap, ram), (heap, ram)) := rfl
  rw [hget]; simp only []; rw [hw]; rfl

private theorem evalExprWith_mutPtrEq [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {le re : MutExpr F} {s s1 : MutStore F} {lv rv v : MutSourceValue F}
    {heap : MutHeap F} {ram : MutRam F}
    (hl : evalExprWith p h natDec locals fuel le s = .ok (lv, s1))
    (hr : evalExprWith p h natDec locals fuel re s1 = .ok (rv, (heap, ram)))
    (heq : evalMutPtrEq ram lv rv = .ok v) :
    evalExprWith p h natDec locals (fuel + 1) (.mutPtrEq le re) s = .ok (v, (heap, ram)) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, hl, hr]
  have hget : (get : MutEvaluation F (MutStore F)) (heap, ram) = .ok ((heap, ram), (heap, ram)) := rfl
  rw [hget]; simp only []; rw [heq]; rfl

private theorem evalExprWith_assertEq [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {a : Aiur.Assertion} {le re : MutExpr F} {s s1 s2 : MutStore F}
    {lv rv v : MutSourceValue F}
    (hl : evalExprWith p h natDec locals fuel le s = .ok (lv, s1))
    (hr : evalExprWith p h natDec locals fuel re s1 = .ok (rv, s2))
    (ha : evalAssertEq a lv rv = .ok v) :
    evalExprWith p h natDec locals (fuel + 1) (.assertEq a le re) s = .ok (v, s2) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, hl, hr]
  rw [ha]; rfl

private theorem evalExprWith_binary [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {op : Aiur.BinOp} {le re : MutExpr F} {s s1 s2 : MutStore F}
    {lv rv v : MutSourceValue F}
    (hl : evalExprWith p h natDec locals fuel le s = .ok (lv, s1))
    (hr : evalExprWith p h natDec locals fuel re s1 = .ok (rv, s2))
    (hb : evalBinOp op lv rv = .ok v) :
    evalExprWith p h natDec locals (fuel + 1) (.binary op le re) s = .ok (v, s2) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, hl, hr]
  rw [hb]; rfl

private theorem evalExprWith_construct1 [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {en cn : String} {e : MutExpr F} {s s1 : MutStore F} {v : MutSourceValue F}
    (he : evalExprWith p h natDec locals fuel e s = .ok (v, s1)) :
    evalExprWith p h natDec locals (fuel + 1) (.construct en cn [e]) s =
      .ok (.construct en cn [v], s1) := by
  simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure, he]

private theorem evalExprWith_tuple2 [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {e1 e2 : MutExpr F} {s s1 s2 : MutStore F} {v1 v2 : MutSourceValue F}
    (h1 : evalExprWith p h natDec locals fuel e1 s = .ok (v1, s1))
    (h2 : evalExprWith p h natDec locals fuel e2 s1 = .ok (v2, s2)) :
    evalExprWith p h natDec locals (fuel + 1) (.tuple [e1, e2]) s =
      .ok (.tuple [v1, v2], s2) := by
  simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure, h1, h2]

private theorem evalExprWith_call2 [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {name : String} {e1 e2 : MutExpr F} {s s1 s2 : MutStore F}
    {v1 v2 : MutSourceValue F} {bs : MutEnvironment F Nat} {body : MutExpr F}
    (h1 : evalExprWith p h natDec locals fuel e1 s = .ok (v1, s1))
    (h2 : evalExprWith p h natDec locals fuel e2 s1 = .ok (v2, s2))
    (hprep : prepareCall p name [v1, v2] = .ok (bs, body)) :
    evalExprWith p h natDec locals (fuel + 1) (.call name [e1, e2]) s =
      evalExprWith p h natDec bs fuel body s2 := by
  simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure, h1, h2]
  rw [hprep]; rfl

private theorem evalExprWith_match [Field F] [DecidableEq F]
    {p : MutProgram F} {h : MutHintProvider F p.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat}
    {fuel : Nat} {sc : MutExpr F} {arms : List (MutPattern F × MutExpr F)}
    {s s1 : MutStore F} {v : MutSourceValue F} {bs : MutEnvironment F Nat} {body : MutExpr F}
    (hsc : evalExprWith p h natDec locals fuel sc s = .ok (v, s1))
    (harm : selectArm v arms = some (bs, body)) :
    evalExprWith p h natDec locals (fuel + 1) (.matchValue sc arms) s =
      evalExprWith p h natDec (bs ++ locals) fuel body s1 := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, hsc, harm]

private theorem bindings_bind [DecidableEq F] (name : String) (v : MutValue F A) :
    (MutPattern.bind name).bindings v = some [(name, v)] := by
  simp [MutPattern.bindings]

private theorem bindings_wildcard [DecidableEq F] (v : MutValue F A) :
    (MutPattern.wildcard : MutPattern F).bindings v = some [] := by
  simp [MutPattern.bindings]

private theorem prepareCall_two [DecidableEq F] {p : MutProgram F} {name p1 p2 : String}
    {t1 t2 res : MutTy} {body : MutExpr F} {isMut : Bool} {v1 v2 : MutSourceValue F}
    (hfn : p.findFunction? name = some ⟨name, [(p1, t1), (p2, t2)], res, body, isMut⟩)
    (ht1 : v1.type = t1) (hw1 : v1.wellFormed p.enums = true)
    (ht2 : v2.type = t2) (hw2 : v2.wellFormed p.enums = true) :
    prepareCall p name [v1, v2] = .ok ([(p1, v1), (p2, v2)], body) := by
  simp [prepareCall, hfn, ht1, hw1, ht2, hw2, bind, Except.bind, pure, Except.pure]

private theorem sampleProg_eval_swap [Field F] [DecidableEq F] (x y : F) (fuel : Nat) :
    evalExprWith (sampleProg F) MutHintProvider.unavailable MutNatDecoder.none
      [("a", .mutPtr .field 0), ("b", .mutPtr .field 1)] (fuel + 6)
      (.letValue (.bind "va") (.read (.var "a"))
        (.letValue (.bind "vb") (.read (.var "b"))
          (.letValue .wildcard (.write (.var "a") (.var "vb"))
            (.letValue .wildcard (.write (.var "b") (.var "va")) (.tuple [])))))
      ([], [.field x, .field y]) =
      .ok (.tuple [], ([], [.field y, .field x])) := by
  refine (evalExprWith_let (v := .field x) (s1 := ([], [.field x, .field y])) (bs := [("va", .field x)]) ?_ (bindings_bind _ _)).trans ?_
  · exact evalExprWith_read (evalExprWith_var rfl) (by simp [readRam, MutValue.type])
  refine (evalExprWith_let (v := .field y) (s1 := ([], [.field x, .field y])) (bs := [("vb", .field y)]) ?_ (bindings_bind _ _)).trans ?_
  · exact evalExprWith_read (evalExprWith_var rfl) (by simp [readRam, MutValue.type])
  refine (evalExprWith_let (v := .tuple []) (s1 := ([], [.field y, .field y])) (bs := []) ?_ (bindings_wildcard _)).trans ?_
  · exact evalExprWith_write (evalExprWith_var rfl) (evalExprWith_var rfl) (by simp [writeRam, MutValue.type])
  refine (evalExprWith_let (v := .tuple []) (s1 := ([], [.field y, .field x])) (bs := []) ?_ (bindings_wildcard _)).trans ?_
  · exact evalExprWith_write (evalExprWith_var rfl) (evalExprWith_var rfl) (by simp [writeRam, MutValue.type])
  exact evalExprWith_unit

private theorem sampleProg_eval_bump [Field F] [DecidableEq F] (x y d : F) (fuel : Nat) :
    evalExprWith (sampleProg F) MutHintProvider.unavailable MutNatDecoder.none
      [("p", .mutPtr .field 0), ("s", .construct "Step" "Add" [.field d])] (fuel + 7)
      (.letValue (.bind "cur") (.read (.var "p"))
        (.letValue (.bind "next")
          (.matchValue (.var "s")
            [(.construct "Step" "Inc" [], .call "pure_add" [.var "cur", .literal 1]),
             (.construct "Step" "Add" [.bind "d"], .call "pure_add" [.var "cur", .var "d"])])
          (.letValue .wildcard (.write (.var "p") (.var "next")) (.read (.var "p")))))
      ([], [.field y, .field x]) =
      .ok (.field (y + d), ([], [.field (y + d), .field x])) := by
  have hAddPrep :
      prepareCall (sampleProg F) "pure_add" ([.field y, .field d] : List (MutSourceValue F)) =
        .ok ([("x", .field y), ("y", .field d)], .binary .add (.var "x") (.var "y")) :=
    prepareCall_two sampleProg_find_pure_add (by simp [MutValue.type]) (by simp)
      (by simp [MutValue.type]) (by simp)
  refine (evalExprWith_let (v := .field y) (s1 := ([], [.field y, .field x])) (bs := [("cur", .field y)]) ?_ (bindings_bind _ _)).trans ?_
  · exact evalExprWith_read (evalExprWith_var rfl) (by simp [readRam, MutValue.type])
  refine (evalExprWith_let (v := .field (y + d)) (s1 := ([], [.field y, .field x])) (bs := [("next", .field (y + d))]) ?_ (bindings_bind _ _)).trans ?_
  · refine (evalExprWith_match (v := .construct "Step" "Add" [.field d]) (s1 := ([], [.field y, .field x]))
      (bs := [("d", .field d)]) (body := .call "pure_add" [.var "cur", .var "d"])
      (evalExprWith_var rfl) (by simp [selectArm, MutPattern.bindings, MutPattern.bindingsList])).trans ?_
    refine (evalExprWith_call2 (v1 := .field y) (v2 := .field d)
      (s1 := ([], [.field y, .field x])) (s2 := ([], [.field y, .field x]))
      (evalExprWith_var rfl) (evalExprWith_var rfl) hAddPrep).trans ?_
    exact evalExprWith_binary (evalExprWith_var rfl) (evalExprWith_var rfl) rfl
  refine (evalExprWith_let (v := .tuple []) (s1 := ([], [.field (y + d), .field x])) (bs := []) ?_ (bindings_wildcard _)).trans ?_
  · exact evalExprWith_write (evalExprWith_var rfl) (evalExprWith_var rfl) (by simp [writeRam, MutValue.type])
  exact evalExprWith_read (evalExprWith_var rfl) (by simp [readRam, MutValue.type])

private theorem eval_of_steps [Field F] [DecidableEq F] {p : MutProgram F}
    {name : String} {args : List (MutSourceValue F)} {fuel : Nat}
    {locals : MutEnvironment F Nat} {body : MutExpr F}
    {res : MutSourceValue F} {st : MutStore F}
    (htc : typecheck p = .ok ())
    (hentry : checkEntry p name = .ok ())
    (hprep : prepareCall p name args = .ok (locals, body))
    (heval : evalExprWith p MutHintProvider.unavailable MutNatDecoder.none locals fuel body ([], []) = .ok (res, st)) :
    eval p name args fuel = .ok res := by
  simp only [eval, run, htc, hentry, hprep, heval, bind, Except.bind, Except.map]

/-- End-to-end kernel-verified sanity theorem: the elaborated mutable program
`sampleCounterSwap` typechecks and evaluates `counter_swap(x, y)` to `(y + 5, x)`
for every field `F` and every `(x, y : F)`. -/
theorem sampleCounterSwap_eval [Field F] [DecidableEq F] (x y : F) :
    eval (sampleCounterSwap.toField F) "counter_swap" [.field x, .field y] 20 =
      .ok (.tuple [.field (y + 5), .field x]) := by
  have hPrep := prepareCall_two (v1 := (.field x : MutSourceValue F)) (v2 := .field y)
    sampleProg_find_counter_swap (by simp [MutValue.type]) (by simp)
    (by simp [MutValue.type]) (by simp)
  have hSwapPrep := prepareCall_two
    (v1 := (.mutPtr .field 0 : MutSourceValue F)) (v2 := .mutPtr .field 1)
    sampleProg_find_swap (by simp [MutValue.type]) (by simp)
    (by simp [MutValue.type]) (by simp)
  have hBumpPrep := prepareCall_two
    (v1 := (.mutPtr .field 0 : MutSourceValue F)) (v2 := .construct "Step" "Add" [.field (5 : F)])
    sampleProg_find_bump (by simp [MutValue.type]) (by simp)
    (by simp [MutValue.type])
    (by simp [sampleProg_enums, MutValue.wellFormed, MutDeclarations.findConstructor?,
          MutDeclarations.findEnum?, MutValue.type])
  have hBody :
      evalExprWith (sampleProg F) MutHintProvider.unavailable MutNatDecoder.none
        [("x", .field x), ("y", .field y)] 20
        (.letValue (.bind "a") (.alloc (.var "x"))
          (.letValue (.bind "b") (.alloc (.var "y"))
            (.letValue .wildcard
              (.assertEq ⟨some "same cell", true⟩ (.mutPtrEq (.var "a") (.var "a")) (.literal 1))
              (.letValue .wildcard
                (.assertEq ⟨some "distinct cells", true⟩ (.mutPtrEq (.var "a") (.var "b")) (.literal 0))
                (.letValue .wildcard (.call "swap" [.var "a", .var "b"])
                  (.letValue (.bind "r") (.call "bump" [.var "a", .construct "Step" "Add" [.literal 5]])
                    (.tuple [.var "r", .read (.var "b")])))))))
        ([], []) =
        .ok (.tuple [.field (y + 5), .field x], ([], [.field (y + 5), .field x])) := by
    refine (evalExprWith_let (v := .mutPtr .field 0) (s1 := ([], [.field x]))
      (bs := [("a", .mutPtr .field 0)]) ?_ (bindings_bind _ _)).trans ?_
    · exact evalExprWith_alloc (evalExprWith_var rfl) (by simp [MutValue.type])
    refine (evalExprWith_let (v := .mutPtr .field 1) (s1 := ([], [.field x, .field y]))
      (bs := [("b", .mutPtr .field 1)]) ?_ (bindings_bind _ _)).trans ?_
    · exact evalExprWith_alloc (evalExprWith_var rfl) (by simp [MutValue.type])
    refine (evalExprWith_let (v := .tuple []) (s1 := ([], [.field x, .field y]))
      (bs := []) ?_ (bindings_wildcard _)).trans ?_
    · exact evalExprWith_assertEq (lv := .field 1) (rv := .field 1) (s1 := ([], [.field x, .field y]))
        (evalExprWith_mutPtrEq (lv := .mutPtr .field 0) (rv := .mutPtr .field 0)
          (s1 := ([], [.field x, .field y]))
          (evalExprWith_var rfl) (evalExprWith_var rfl) (by simp [evalMutPtrEq]))
        evalExprWith_literal
        (by simp [evalAssertEq, MutValue.pointerFree])
    refine (evalExprWith_let (v := .tuple []) (s1 := ([], [.field x, .field y]))
      (bs := []) ?_ (bindings_wildcard _)).trans ?_
    · exact evalExprWith_assertEq (lv := .field 0) (rv := .field 0) (s1 := ([], [.field x, .field y]))
        (evalExprWith_mutPtrEq (lv := .mutPtr .field 0) (rv := .mutPtr .field 1)
          (s1 := ([], [.field x, .field y]))
          (evalExprWith_var rfl) (evalExprWith_var rfl) (by simp [evalMutPtrEq]))
        evalExprWith_literal
        (by simp [evalAssertEq, MutValue.pointerFree])
    refine (evalExprWith_let (v := .tuple []) (s1 := ([], [.field y, .field x]))
      (bs := []) ?_ (bindings_wildcard _)).trans ?_
    · refine (evalExprWith_call2 (v1 := .mutPtr .field 0) (v2 := .mutPtr .field 1)
        (s1 := ([], [.field x, .field y])) (s2 := ([], [.field x, .field y]))
        (evalExprWith_var rfl) (evalExprWith_var rfl) hSwapPrep).trans ?_
      exact sampleProg_eval_swap x y 8
    refine (evalExprWith_let (v := .field (y + 5)) (s1 := ([], [.field (y + 5), .field x]))
      (bs := [("r", .field (y + 5))]) ?_ (bindings_bind _ _)).trans ?_
    · refine (evalExprWith_call2 (v1 := .mutPtr .field 0) (v2 := .construct "Step" "Add" [.field 5])
        (s1 := ([], [.field y, .field x])) (s2 := ([], [.field y, .field x]))
        (evalExprWith_var rfl) (evalExprWith_construct1 evalExprWith_literal) hBumpPrep).trans ?_
      exact sampleProg_eval_bump x y 5 6
    exact evalExprWith_tuple2 (evalExprWith_var rfl)
      (evalExprWith_read (evalExprWith_var rfl) (by simp [readRam, MutValue.type]))
  exact eval_of_steps sampleProg_typecheck sampleProg_checkEntry hPrep hBody

private def sampleAllSyntax : MutProgram Nat := aiur_mut⟦
  table keys : (Field,) { (1,), (2,) }
  table vals : Field { 10, 20 }
  map lookup(k: Field) -> Field = keys => vals;

  fn pure_features((a, b): (Field, Field)) -> Field {
    let p = &a;
    let q = &b;
    let same = ptr_eq(p, p);
    let diff = ptr_eq(p, q);
    assert_eq!(same, 1);
    constrain_eq!(diff, 0, "distinct rom cells");
    let nested = (a, (*p, *q));
    let x = nested.0 + nested.1.0 - nested.1.1 * 2 / 1 + (-a);
    let h1 = hint::<Field>("ch", x);
    let h2 = hint::<Field>(h1);
    { let z = lookup(1); z + h2 }
  }
⟧

private def sampleAllSyntaxStr : MutProgram Nat := aiur_mut% "
  /* Block comment covering tables, maps, ROM pointers, projections, arithmetic, hints. */
  table keys : (Field,) { (1,), (2,) }
  table vals : Field { 10, 20 }
  map lookup(k: Field) -> Field = keys => vals;

  fn pure_features((a, b): (Field, Field)) -> Field {
    let p = &a;
    let q = &b;
    let same = ptr_eq(p, p);
    let diff = ptr_eq(p, q);
    assert_eq!(same, 1);
    constrain_eq!(diff, 0, \"distinct rom cells\");
    let nested = (a, (*p, *q));
    let x = nested.0 + nested.1.0 - nested.1.1 * 2 / 1 + (-a);
    let h1 = hint::<Field>(\"ch\", x);
    let h2 = hint::<Field>(h1);
    { let z = lookup(1); z + h2 }
  }
"

example : sampleAllSyntax = sampleAllSyntaxStr := rfl

private def sampleNoMemo : MutProgram Nat := aiur_mut⟦
  no_memo;

  fn fast_square(x: Field) -> Field {
    x * x
  }

  mut fn fast_bump(x: Field) -> Field {
    let p = alloc(x);
    write(p, fast_square(read(p)));
    read(p)
  }
⟧

private def sampleNoMemoStr : MutProgram Nat := aiur_mut% "
  no_memo;

  fn fast_square(x: Field) -> Field {
    x * x
  }

  mut fn fast_bump(x: Field) -> Field {
    let p = alloc(x);
    write(p, fast_square(read(p)));
    read(p)
  }
"

example : sampleNoMemo = sampleNoMemoStr := rfl

example :
    sampleNoMemo.noMemoize = true ∧
    sampleNoMemo.functions.map (fun f => (f.name, f.isMutable)) =
      [("fast_square", false), ("fast_bump", true)] := ⟨rfl, rfl⟩

private def sampleSlice : MutProgram Nat := aiur_mut⟦
  fn pure_len(s: &mut [Field]) -> Field {
    let tail = slice_sub(s, 1, slice_len(s) - 1);
    slice_len(tail)
  }

  fn unbox_slice(p: &&mut [Field]) -> &mut [Field] {
    *p
  }

  mut fn slice_demo(x: Field, y: Field) -> (Field, Field) {
    let s = alloc_slice(x, 3);
    slice_write(s, 1, y);
    let sub = slice_sub(unbox_slice(&s), 1, 2);
    let first = slice_read(sub, 0);
    (first, pure_len(s))
  }
⟧

private def sampleSliceStr : MutProgram Nat := aiur_mut% "
  fn pure_len(s: &mut [Field]) -> Field {
    let tail = slice_sub(s, 1, slice_len(s) - 1);
    slice_len(tail)
  }

  fn unbox_slice(p: &&mut [Field]) -> &mut [Field] {
    *p
  }

  mut fn slice_demo(x: Field, y: Field) -> (Field, Field) {
    let s = alloc_slice(x, 3);
    slice_write(s, 1, y);
    let sub = slice_sub(unbox_slice(&s), 1, 2);
    let first = slice_read(sub, 0);
    (first, pure_len(s))
  }
"

example : sampleSlice = sampleSliceStr := rfl

end Aiur.Mutable

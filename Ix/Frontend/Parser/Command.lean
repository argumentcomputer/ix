/-
  Ix.Frontend.Parser.Command: Pure, total top-level command and module parser
  for the Ix Frontend (`import #<hash>`, `import Mod`, `map Name := #<hash>`,
  `def`, `abbrev`, `theorem`, `axiom`, `opaque`, `instance`, `inductive`,
  `structure`, `class`, `namespace`, `section`, `end`, `variable`, `universe`,
  `open`, `mutual`, and operator declarations).
-/
module

public import Ix.Frontend.Parser.Term

@[expose] public section

namespace Ix.Frontend.Parser

/-! ## Declaration Modifiers & Header Helpers -/

/-- Monomorphic helper: push all `Stx` children onto `ParserState`. -/
def pushStxList (s : ParserState) : List Stx → ParserState
  | [] => s
  | a :: rest => pushStxList (s.pushSyntax a) rest

/-- Parse zero or more declaration modifiers (`@[attr1, ...]`, `private`, `protected`, `noncomputable`, `partial`, `unsafe`). -/
def declModifiersLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | some (.atom _ kw) =>
        match kw with
        | .cons b0 rest =>
          if (Nat.beq b0 112 && (Sym.beq rest (s% "rivate") || Sym.beq rest (s% "rotected") || Sym.beq rest (s% "artial"))) ||
             (Nat.beq b0 110 && Sym.beq rest (s% "oncomputable")) ||
             (Nat.beq b0 117 && Sym.beq rest (s% "nsafe")) then
            (tokenFn ctx s).bindState fun s =>
              declModifiersLoop ctx s fuel
          else if Nat.beq b0 64 && Sym.beq rest (s% "[") then
            let iniSz := s.stackSize
            (symbolFn (s% "@[") ctx s).bindState fun s =>
            (sepBy1IdentCommaFn ctx s).bindState fun s =>
            (symbolFn (s% "]") ctx s).bindState fun s =>
              if s.hasError then s else
              let attrsNull := s.stxStack.getD (iniSz + 1)
              let s := s.shrinkStack iniSz
              let s := pushStxList s (Syntax.getArgs attrsNull).toList
              declModifiersLoop ctx s fuel
          else s
        | .nil => s
      | _ => s

def declModifiersFn : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    (declModifiersLoop ctx s 8).bindState fun s =>
      s.mkNode SyntaxKindF.modifiersKind iniSz

/-- Parse a declaration identifier with optional `.{u, v}` universe parameters:
    pushes `ident` and a `SyntaxKindF.univParamsKind` node. -/
def declIdFn : ParserFn := fun ctx s =>
  (identFn ctx s).bindState fun s =>
    if s.hasError then s else
    bindPeek ctx s fun tok? s =>
      if tokIsAtom (tok?) (s% ".{") then
        let iniSz := s.stackSize
        (symbolFn (s% ".{") ctx s).bindState fun s =>
        (sepBy1IdentCommaFn ctx s).bindState fun s =>
        (symbolFn (s% "}") ctx s).bindState fun s =>
          if s.hasError then s else
          let paramsNull := s.stxStack.getD (iniSz + 1)
          let s := s.shrinkStack iniSz
          s.pushSyntax (Syntax.mkNodeF SyntaxKindF.univParamsKind (Syntax.getArgsStx paramsNull))
      else
        s.pushSyntax (Syntax.mkNodeF SyntaxKindF.univParamsKind .snil)

/-- Parse zero or more bracketed or simple binders on a declaration signature. -/
def declBindersFn : ParserFn :=
  manyBracketedBinderFn (termStep parseFuel)

/-- Parse optional `: valuePrefix? type` return type annotation on a declaration.
    Pushes `valuePrefix` and `typeOrNull`. -/
def optDeclSigTypeFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% ":") then
      (symbolFn (s% ":") ctx s).bindState fun s =>
        let s := s.popSyntax -- drop `:`
        (valuePrefixFn ctx s).bindState fun s =>
          if s.hasError then s else
          withPrecFn 0 termFn ctx s
    else
      let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
      s.pushSyntax (Syntax.mkNullNodeF .snil)

/-- Parse `: valuePrefix? type` (required) on `axiom` / `theorem` / `instance`.
    Pushes `valuePrefix` and `type`. -/
def reqDeclSigTypeFn : ParserFn := fun ctx s =>
  (symbolFn (s% ":") ctx s).bindState fun s =>
    if s.hasError then s else
    let s := s.popSyntax -- drop `:`
    (valuePrefixFn ctx s).bindState fun s =>
      if s.hasError then s else
      withPrecFn 0 termFn ctx s

/-! ## Inductive Constructors & Structure Fields -/

/-- Cold helper: check if an atom keyword starting with `a..v` starts a top-level command. -/
def isCommandStartAtom (b0 : Nat) (rest : Sym) : Bool :=
  if Nat.beq b0 100 then Sym.beq rest (s% "ef") || Sym.beq rest (s% "eriving")
  else if Nat.beq b0 116 then Sym.beq rest (s% "heorem")
  else if Nat.beq b0 115 then Sym.beq rest (s% "tructure") || Sym.beq rest (s% "ection")
  else if Nat.beq b0 105 then Sym.beq rest (s% "nductive") || Sym.beq rest (s% "nstance") || Sym.beq rest (s% "mport")
  else if Nat.beq b0 97 then Sym.beq rest (s% "bbrev") || Sym.beq rest (s% "xiom")
  else if Nat.beq b0 99 then Sym.beq rest (s% "lass")
  else if Nat.beq b0 101 then Sym.beq rest (s% "nd") || Sym.beq rest (s% "xport")
  else if Nat.beq b0 108 then Sym.beq rest (s% "emma")
  else if Nat.beq b0 109 then Sym.beq rest (s% "utual")
  else if Nat.beq b0 110 then Sym.beq rest (s% "amespace") || Sym.beq rest (s% "oncomputable")
  else if Nat.beq b0 111 then Sym.beq rest (s% "pen") || Sym.beq rest (s% "paque")
  else if Nat.beq b0 112 then Sym.beq rest (s% "rivate") || Sym.beq rest (s% "rotected") || Sym.beq rest (s% "artial")
  else if Nat.beq b0 117 then Sym.beq rest (s% "niverse") || Sym.beq rest (s% "nsafe")
  else if Nat.beq b0 118 then Sym.beq rest (s% "ariable")
  else if Nat.beq b0 64 then Sym.beq rest (s% "[")
  else if Nat.beq b0 35 then Sym.beq rest (s% "merge")
  else false

/-- Cold helper: check if a non-reserved identifier word starts a top-level command (`map`, `infix*`, `notation`, `macro*`). -/
def isCommandStartWord (b0 : Nat) (rest : Sym) : Bool :=
  if Nat.beq b0 109 then Sym.beq rest (s% "ap") || Sym.beq rest (s% "acro") || Sym.beq rest (s% "acro_rules")
  else if Nat.beq b0 105 then Sym.beq rest (s% "nfixl") || Sym.beq rest (s% "nfixr") || Sym.beq rest (s% "nfix")
  else if Nat.beq b0 112 then Sym.beq rest (s% "refix") || Sym.beq rest (s% "ostfix")
  else if Nat.beq b0 110 then Sym.beq rest (s% "otation")
  else if Nat.beq b0 115 then Sym.beq rest (s% "yntax")
  else false

/-- Check if the next token starts a new top-level command (O(1) first-byte dispatch!). -/
def isCommandStart (tok : Stx) : Bool :=
  match tok with
  | .atom _ (.cons b0 rest) =>
    if (Nat.ble 97 b0 && Nat.ble b0 118) || Nat.beq b0 64 || Nat.beq b0 35 then
      isCommandStartAtom b0 rest
    else false
  | .ident _ _ (.str .anon (.cons b0 rest)) =>
    if Nat.beq b0 109 || Nat.beq b0 105 || Nat.beq b0 112 || Nat.beq b0 110 || Nat.beq b0 115 then
      isCommandStartWord b0 rest
    else false
  | _ => false

/-- Parse a single inductive constructor `| ctorName binders* [: type]`. -/
def ctorDeclFn : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    (symbolFn (s% "|") ctx s).bindState fun s =>
      if s.hasError then s else
      (identFn ctx s).bindState fun s =>
        if s.hasError then s else
        (declBindersFn ctx s).bindState fun s =>
          if s.hasError then s else
          (optDeclSigTypeFn ctx s).bindState fun s =>
            if s.hasError then s else
            s.mkNode SyntaxKindF.ctorDecl iniSz

/-- Parse an optional `deriving C1, C2` clause at the end of an `inductive` or `structure`. -/
def optDerivingFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% "deriving") then
      (symbolFn (s% "deriving") ctx s).bindState fun s =>
        let s := s.popSyntax
        sepBy1IdentCommaFn ctx s
    else
      s.pushSyntax (Syntax.mkNullNodeF .snil)

/-- Parse a single structure/class field declaration:
    either `(@[shared] field1 field2 : Type)` or `@[shared] field1 : Type [:= default]`. -/
def structFieldDeclFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    match tok? with
    | none => s.mkEOIError [(s% "field declaration")]
    | some tok =>
      if Syntax.getAtomSym tok == (s% "|") || (isCommandStart tok && !stxIsAtom tok (s% "@[")) then
        s.mkUnexpectedError (s% "end of structure fields")
      else
        let iniSz := s.stackSize
        let iniPos := s.pos
        let iniBytes := s.remBytes
        if stxIsAtom (tok) (s% "(") || stxIsAtom (tok) (s% "{") then
          let closeSym := if Syntax.getAtomSym tok == (s% "(") then (s% ")") else (s% "}")
          (tokenFn ctx s).bindState fun s =>
          (fieldPrefixFn false ctx s).bindState fun s =>
            if s.hasError then s else
            (many1IdentFn ctx s).bindState fun s =>
              if s.hasError then s else
              (symbolFn (s% ":") ctx s).bindState fun s =>
                if s.hasError then s else
                let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                (withPrecFn 0 termFn ctx s).bindState fun s =>
                (optionalFn (seqFn (symbolFn (s% ":=")) (withPrecFn 0 termFn)) ctx s).bindState fun s =>
                (symbolFn closeSym ctx s).bindState fun s =>
                  s.mkNode SyntaxKindF.fieldDecl iniSz
        else if stxIsAtom tok (s% "@[") then
          -- Distinguish field mode `@[shared]` / `@[erased]` from a following command `@[no_rc] def ...`
          let sPref := fieldPrefixFn true ctx s
          if sPref.hasError then sPref
          else if Nat.beq sPref.pos iniPos then
            (sPref.restore iniSz iniPos iniBytes).mkUnexpectedError (s% "end of structure fields")
          else
            (many1IdentFn ctx sPref).bindState fun s =>
              if s.hasError then s else
              (symbolFn (s% ":") ctx s).bindState fun s =>
                if s.hasError then s else
                let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                (withPrecFn 0 termFn ctx s).bindState fun s =>
                (optionalFn (seqFn (symbolFn (s% ":=")) (withPrecFn 0 termFn)) ctx s).bindState fun s =>
                  s.mkNode SyntaxKindF.fieldDecl iniSz
        else
          let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.binderPrefix .snil)
          (many1IdentFn ctx s).bindState fun s =>
            if s.hasError then s else
            (symbolFn (s% ":") ctx s).bindState fun s =>
              if s.hasError then s else
              let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
              (withPrecFn 0 termFn ctx s).bindState fun s =>
              (optionalFn (seqFn (symbolFn (s% ":=")) (withPrecFn 0 termFn)) ctx s).bindState fun s =>
                s.mkNode SyntaxKindF.fieldDecl iniSz

/-- First-order zero-or-more `ctorDeclFn` loop. -/
def manyCtorDeclLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := ctorDeclFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyCtorDeclLoop ctx s' fuel

def manyCtorDeclFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyCtorDeclLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order zero-or-more `structFieldDeclFn` loop. -/
def manyStructFieldDeclLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := structFieldDeclFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyStructFieldDeclLoop ctx s' fuel

def manyStructFieldDeclFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyStructFieldDeclLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-! ## Top-Level Command Parser -/

/-- Parse a single `where` helper binding. -/
def whereItemFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iSz := s.stackSize
  let st := (optionalFn (symbolFn (s% "|")) ctx s).popSyntax
  bindPeek ctx st fun nextTok? st =>
    match nextTok? with
    | none => st.mkUnexpectedError (s% "end of where block")
    | some t =>
      if isCommandStart t then
        st.mkUnexpectedError (s% "end of where block")
      else
        let st := binderPrefixFn ctx st
        let st := identFn ctx st
        if st.hasError then st else
        let st := manySimpleOrBracketedBinderFn (termStep parseFuel) ctx st
        let st := optionalFn (fun c2 st2 =>
          let st2 := symbolFn (s% ":") c2 st2
          if st2.hasError then st2 else
          let st2 := valuePrefixFn c2 st2
          if st2.hasError then st2 else
          withPrecFn 0 termFn c2 st2) ctx st
        if st.hasError then st else
        bindPeek ctx st fun rhsTok? st =>
          let stAfterRhs :=
            if tokIsAtom (rhsTok?) (s% "|") then
              let st := st.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))
              many1MatchAltFn (termStep parseFuel) ctx st
            else
              let st := symbolFn (s% ":=") ctx st
              if st.hasError then st else withPrecFn 0 termFn ctx st
          stAfterRhs.mkNode SyntaxKindF.nullKind iSz

def manyWhereItemLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := whereItemFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyWhereItemLoop ctx s' fuel

def many1WhereItemFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := whereItemFn ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyWhereItemLoop ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Monomorphic helper: wrap `bodyStx` in nested `letRecTerm` nodes for `where` items. -/
def wrapWhereItems (bodyStx : Stx) : List Stx → Stx
  | [] => bodyStx
  | item :: rest =>
    let accBody := wrapWhereItems bodyStx rest
    let bPref     := Syntax.getArg item 0
    let idStx     := Syntax.getArg item 1
    let binders   := Syntax.getArg item 2
    let optTy     := Syntax.getArg item 3
    let colEq     := Syntax.getArg item 4
    let valOrAlts := Syntax.getArg item 5
    Syntax.mkNodeListF SyntaxKindF.letRecTerm
      [Syntax.mkSimpleAtomF (s% "let"), Syntax.mkSimpleAtomF (s% "rec"),
        bPref, idStx, binders, optTy, colEq, valOrAlts, Syntax.mkNullNodeF .snil, accBody]

/-- Parse an optional `where` block at the end of a `def`/`theorem`, wrapping the body
    on top of the syntax stack in nested `SyntaxKindF.letRecTerm` nodes. -/
def optWhereClauseFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% "where") then
      (symbolFn (s% "where") ctx s).bindState fun s =>
        let s := s.popSyntax -- drop `where`
        (many1WhereItemFn ctx s).bindState fun s =>
          if s.hasError then s else
          let itemsNull := s.stxStack.back
          let s := s.popSyntax
          let bodyStx := s.stxStack.back
          let s := s.popSyntax
          let wrappedBody := wrapWhereItems bodyStx (Syntax.getArgs itemsNull).toList
          s.pushSyntax wrappedBody
    else
s

/-- Parse items of a `notation`, `syntax`, or `macro` pattern until `=>`, `↦`, or trailing `: cat`.
    Structurally recursive on `fuel : Nat`. -/
def parseNotationItemsLoop : Nat → IxParserContext → ParserState → ParserState
  | 0, _, s => s
  | fuel + 1, ctx, s =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s
      | some (.atom _ sym) =>
        if Sym.beq sym (s% "=>") || Sym.beq sym (s% "↦") then s
        else if Sym.beq sym (s% ":") then
          (symbolFn (s% ":") ctx s).bindState fun s =>
            let s := s.popSyntax
            (identFn ctx s).bindState fun s =>
              if s.hasError then s else s.popSyntax
        else if Sym.beq sym (s% "(") then
          let pSz := s.stackSize
          (symbolFn (s% "(") ctx s).bindState fun s =>
            let s := s.popSyntax
            (identFn ctx s).bindState fun s =>
              if s.hasError then s else
              (optionalFn (seqFn (symbolFn (s% ":")) (orelseFn numLitFn identFn)) ctx s).bindState fun s =>
                let s := s.popSyntax
                (symbolFn (s% ")") ctx s).bindState fun s =>
                  if s.hasError then s else
                  let idStx := s.stxStack.getD pSz
                  let s := s.shrinkStack pSz
                  let s := s.pushSyntax idStx
                  parseNotationItemsLoop fuel ctx s
        else s
      | some (.node _ k _) =>
        if k == SyntaxKindF.strLit then
          (tokenFn ctx s).bindState fun s =>
            parseNotationItemsLoop fuel ctx s
        else
          s
      | some (.ident ..) =>
        let iSz := s.stackSize
        (identFn ctx s).bindState fun s =>
          bindPeek ctx s fun next? s =>
            if tokIsAtom (next?) (s% ":") then
              let afterColonAttempt : ParserFn := fun c st =>
                (symbolFn (s% ":") c st).bindState fun st =>
                  let st := st.popSyntax
                  (orelseFn numLitFn identFn c st).bindState fun st =>
                    if st.hasError then st else
                    bindPeek c st fun afterCat? st =>
                      if tokIsAtom (afterCat?) (s% "=>") || tokIsAtom (afterCat?) (s% "↦") then
                        st.mkUnexpectedError (s% "trailing category")
                      else
                        st.mkNode SyntaxKindF.nullKind iSz
              let plainVar : ParserFn := fun _ st => st
              (tryOrElseFn afterColonAttempt plainVar ctx s).bindState fun s =>
                parseNotationItemsLoop fuel ctx s
            else
              parseNotationItemsLoop fuel ctx s
      | _ => s

/-- Parse a `def`, `abbrev`, `theorem`/`lemma`, or `opaque` declaration after its modifiers. -/
def parseValueDecl (kind : FName) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1 -- include the already-pushed `modifiers` node
    (tokenFn ctx s).bindState fun s =>       -- consume keyword (`def`, `theorem`, etc.)
    (declIdFn ctx s).bindState fun s =>
      if s.hasError then s else
      (declBindersFn ctx s).bindState fun s =>
        if s.hasError then s else
        (optDeclSigTypeFn ctx s).bindState fun s =>
          if s.hasError then s else
          bindPeek ctx s fun tok? s =>
            if tokIsAtom (tok?) (s% ":=") then
              (symbolFn (s% ":=") ctx s).bindState fun s =>
              (withPrecFn 0 termFn ctx s).bindState fun s =>
                if s.hasError then s else
                (optWhereClauseFn ctx s).bindState fun s =>
                  s.mkNode kind iniSz
            else if tokIsAtom (tok?) (s% "|") then
              -- Pattern-matching definition `def f : Nat → Nat | 0 => 1 | n => n`
              (many1MatchAltFn (termStep parseFuel) ctx s).bindState fun s =>
                s.mkNode kind iniSz
            else
              (symbolFn (s% ":=") ctx s).bindState fun s =>
                s.mkNode kind iniSz

/-- Parse an `axiom` declaration after its modifiers. -/
def parseAxiomDecl : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1
    (tokenFn ctx s).bindState fun s => -- consume `axiom`
    (declIdFn ctx s).bindState fun s =>
      if s.hasError then s else
      (declBindersFn ctx s).bindState fun s =>
        if s.hasError then s else
        (reqDeclSigTypeFn ctx s).bindState fun s =>
          s.mkNode SyntaxKindF.axiomDecl iniSz

/-- First-order `instance ... where` field assignment loop. -/
def instanceFieldAssignFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let fSz := s.stackSize
  let st := (optionalFn (symbolFn (s% "|")) ctx s).popSyntax
  let st := identFn ctx st
  if st.hasError then st else
  let st := manySimpleOrBracketedBinderFn (termStep parseFuel) ctx st
  let st := symbolFn (s% ":=") ctx st
  let st := withPrecFn 0 termFn ctx st
  st.mkNode SyntaxKindF.structFieldAssign fSz

def manyInstanceFieldAssignLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := instanceFieldAssignFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyInstanceFieldAssignLoop ctx s' fuel

def manyInstanceFieldAssignFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyInstanceFieldAssignLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Parse an `instance` declaration after its modifiers:
    `instance [name?] binders* : Class args := body` (or `where field := val ...`). -/
def parseInstanceDecl : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1
    (tokenFn ctx s).bindState fun s => -- consume `instance`
      bindPeek ctx s fun tok? s =>
        let sAfterId := match tok? with
          | some (.ident ..) => declIdFn ctx s
          | _ =>
            let s := s.pushSyntax (Syntax.mkSimpleIdentF FName.anon)
            s.pushSyntax (Syntax.mkNodeF SyntaxKindF.univParamsKind .snil)
        sAfterId.bindState fun s =>
          if s.hasError then s else
          (declBindersFn ctx s).bindState fun s =>
            if s.hasError then s else
            (reqDeclSigTypeFn ctx s).bindState fun s =>
              if s.hasError then s else
              bindPeek ctx s fun bodyTok? s =>
                if tokIsAtom (bodyTok?) (s% "where") then
                  (symbolFn (s% "where") ctx s).bindState fun s =>
                    (manyInstanceFieldAssignFn ctx s).bindState fun s =>
                      s.mkNode SyntaxKindF.instanceDecl iniSz
                else
                  (symbolFn (s% ":=") ctx s).bindState fun s =>
                  (withPrecFn 0 termFn ctx s).bindState fun s =>
                    s.mkNode SyntaxKindF.instanceDecl iniSz

/-- Parse an `inductive` declaration after its modifiers. -/
def parseInductiveDecl : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1
    (tokenFn ctx s).bindState fun s => -- consume `inductive`
    (declIdFn ctx s).bindState fun s =>
      if s.hasError then s else
      (declBindersFn ctx s).bindState fun s =>
        if s.hasError then s else
        (optDeclSigTypeFn ctx s).bindState fun s =>
          if s.hasError then s else
          (optionalFn (symbolFn (s% "where")) ctx s).bindState fun s =>
            let s := s.popSyntax -- drop optional `where` wrapper
            (manyCtorDeclFn ctx s).bindState fun s =>
            (optDerivingFn ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.inductiveDecl iniSz

/-- Parse a `structure` or `class` declaration after its modifiers. -/
def parseStructureOrClassDecl (kind : FName) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1
    (tokenFn ctx s).bindState fun s => -- consume `structure` or `class`
    (declIdFn ctx s).bindState fun s =>
      if s.hasError then s else
      (declBindersFn ctx s).bindState fun s =>
        if s.hasError then s else
        -- Optional `extends P1, P2`
        bindPeek ctx s fun extTok? s =>
          let sAfterExt :=
            if tokIsAtom (extTok?) (s% "extends") || tokIsAtom (extTok?) (s% "extending") then
              (tokenFn ctx s).bindState fun s =>
                let s := s.popSyntax
                sepBy1TermCommaFn (termStep parseFuel) false ctx s
            else
              s.pushSyntax (Syntax.mkNullNodeF .snil)
          sAfterExt.bindState fun s =>
            if s.hasError then s else
            (optDeclSigTypeFn ctx s).bindState fun s =>
              if s.hasError then s else
              bindPeek ctx s fun whereTok? s =>
                let sAfterBody :=
                  if tokIsAtom (whereTok?) (s% "where") || tokIsAtom (whereTok?) (s% ":=") then
                    (tokenFn ctx s).bindState fun s =>
                      let s := s.popSyntax
                      let customCtorAttempt : ParserFn := fun c st =>
                        (identFn c st).bindState fun st =>
                          if st.hasError then st else
                          (symbolFn (s% "::") c st).bindState fun st =>
                            if st.hasError then st else
                            st.popSyntax -- keep just `ident`
                      let noCustomCtor : ParserFn := fun _ st =>
                        st.pushSyntax (Syntax.mkNullNodeF .snil)
                      (tryOrElseFn customCtorAttempt noCustomCtor ctx s).bindState fun s =>
                        bindPeek ctx s fun next? s =>
                          if tokIsAtom (next?) (s% "|") then
                            manyCtorDeclFn ctx s
                          else
                            manyStructFieldDeclFn ctx s
                  else
                    let s := s.pushSyntax (Syntax.mkNullNodeF .snil)
                    s.pushSyntax (Syntax.mkNullNodeF .snil)
                sAfterBody.bindState fun s =>
                (optDerivingFn ctx s).bindState fun s =>
                  s.mkNode kind iniSz

/-- First-order `mutual ... end` command loop. -/
def mutualCmdItemFn (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun t? st =>
    if tokIsAtom (t?) (s% "end") || (t?).isNone then st.mkUnexpectedError (s% "end of mutual block")
    else
cmdRec ctx st

def manyMutualCmdLoop (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := mutualCmdItemFn cmdRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyMutualCmdLoop cmdRec ctx s' fuel

def many1MutualCmdFn (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := mutualCmdItemFn cmdRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyMutualCmdLoop cmdRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order `#merge ... end` arm loop. -/
def mergeArmItemFn (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let armSz := s.stackSize
  let st := symbolFn (s% "|") ctx s
  if st.hasError then st else
  let st := identFn ctx st
  if st.hasError then st else
  let st := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx st
  if st.hasError then st else
  let st := cmdRec ctx st
  st.mkNode SyntaxKindF.mergeArm armSz

def manyMergeArmLoop (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := mergeArmItemFn cmdRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyMergeArmLoop cmdRec ctx s' fuel

def many1MergeArmFn (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := mergeArmItemFn cmdRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyMergeArmLoop cmdRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Cold helper: parse non-declaration keyword commands (`import`, `namespace`, `section`,
    `end`, `universe`, `variable`, `open`, `mutual`, `#merge`). -/
def commandNonDeclFn (cmdRec : ParserFn) (kw : Sym) (ctx : IxParserContext) (s : ParserState) :
    Option ParserState :=
  if Sym.beq kw (s% "import") then
    let iniSz := s.stackSize
    let s := (symbolFn (s% "import") ctx s).bindState fun s =>
      bindPeek ctx s fun next? s =>
        match next? with
        | some (.node _ k _) =>
          if k == SyntaxKindF.hashRef then
            (hashRefFn ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.hashImport iniSz
          else
            s.mkUnexpectedError (s% "expected module name or #<hash> after 'import'")
        | _ =>
          (identFn ctx s).bindState fun s =>
            if s.hasError then s else
            bindPeek ctx s fun atTok? s =>
              let sAfterAt :=
                if tokIsAtom (atTok?) (s% "@") then
                  (symbolFn (s% "@") ctx s).bindState fun s =>
                    let s := s.popSyntax
                    hashRefFn ctx s
                else
                  s.pushSyntax (Syntax.mkNullNodeF .snil)
              sAfterAt.bindState fun s =>
                s.mkNode SyntaxKindF.importDecl iniSz
    some s
  else if Sym.beq kw (s% "namespace") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "namespace") ctx s).bindState fun s =>
      (identFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.namespaceDecl iniSz)
  else if Sym.beq kw (s% "section") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "section") ctx s).bindState fun s =>
      (optionalFn identFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.sectionDecl iniSz)
  else if Sym.beq kw (s% "end") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "end") ctx s).bindState fun s =>
      (optionalFn identFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.endDecl iniSz)
  else if Sym.beq kw (s% "universe") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "universe") ctx s).bindState fun s =>
      (many1IdentFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.universeDecl iniSz)
  else if Sym.beq kw (s% "variable") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "variable") ctx s).bindState fun s =>
      (many1BracketedBinderFn (termStep parseFuel) ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.variableDecl iniSz)
  else if Sym.beq kw (s% "open") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "open") ctx s).bindState fun s =>
      (many1IdentFn ctx s).bindState fun s =>
      (optionalFn (fun c st =>
        (symbolFn (s% "(") c st).bindState fun st =>
        (many1IdentFn c st).bindState fun st =>
          symbolFn (s% ")") c st) ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.openDecl iniSz)
  else if Sym.beq kw (s% "mutual") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "mutual") ctx s).bindState fun s =>
      (many1MutualCmdFn cmdRec ctx s).bindState fun s =>
      (symbolFn (s% "end") ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.mutualDecl iniSz)
  else if Sym.beq kw (s% "#merge") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "#merge") ctx s).bindState fun s =>
      (many1MergeArmFn cmdRec ctx s).bindState fun s =>
      (symbolFn (s% "end") ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.mergeConflictDecl iniSz)
  else
    none

/-- Cold helper: parse identifier-led soft-keyword commands (`map`, `infix*`, `notation`, `macro*`). -/
def commandWordFn (word : Sym) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  if word == (s% "map") then
    let iniSz := s.stackSize
    (nonReservedSymbolFn (s% "map") ctx s).bindState fun s =>
    (identFn ctx s).bindState fun s =>
    (symbolFn (s% ":=") ctx s).bindState fun s =>
    (hashRefFn ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.buildMapDecl iniSz
  else if word == (s% "infixl") || word == (s% "infixr") || word == (s% "infix") ||
          word == (s% "prefix") || word == (s% "postfix") then
    let iniSz := s.stackSize
    (tokenFn ctx s).bindState fun s =>
    (optionalFn (seqFn (symbolFn (s% ":")) (orelseFn numLitFn identFn)) ctx s).bindState fun s =>
    (strLitFn ctx s).bindState fun s =>
    (orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s).bindState fun s =>
    (withPrecFn 0 termFn ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.notationDecl iniSz
  else if word == (s% "notation") || word == (s% "syntax") then
    let iniSz := s.stackSize
    (tokenFn ctx s).bindState fun s =>
    (optionalFn (seqFn (symbolFn (s% ":")) (orelseFn numLitFn identFn)) ctx s).bindState fun s =>
      let itemsSz := s.stackSize
      (parseNotationItemsLoop 64 ctx s).bindState fun s =>
      (s.mkNode SyntaxKindF.nullKind itemsSz).bindState fun s =>
        if word == (s% "syntax") then
          s.mkNode SyntaxKindF.notationDecl iniSz
        else
          (orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s).bindState fun s =>
          (withPrecFn 0 termFn ctx s).bindState fun s =>
            s.mkNode SyntaxKindF.notationDecl iniSz
  else if word == (s% "macro") then
    let iniSz := s.stackSize
    (tokenFn ctx s).bindState fun s =>
    (optionalFn (seqFn (symbolFn (s% ":")) (orelseFn numLitFn identFn)) ctx s).bindState fun s =>
      let itemsSz := s.stackSize
      (parseNotationItemsLoop 64 ctx s).bindState fun s =>
      (s.mkNode SyntaxKindF.nullKind itemsSz).bindState fun s =>
      (orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s).bindState fun s =>
      (withPrecFn 0 termFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.macroDecl iniSz
  else if word == (s% "macro_rules") then
    let iniSz := s.stackSize
    (tokenFn ctx s).bindState fun s =>
    (many1MatchAltFn (termStep parseFuel) ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.macroDecl iniSz
  else
    s.mkUnexpectedError (s% "unexpected identifier at top level")

/-- Parse a single top-level command, structurally recursive on `fuel : Nat` (for `mutual ... end`). -/
def commandStep : Nat → ParserFn
  | 0 => fun _ s => s.mkUnexpectedError (s% "parser fuel exhausted in command")
  | fuel + 1 => fun ctx s =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s.mkEOIError [(s% "command")]
      | some (.atom _ kw) =>
        let nonDeclRes :=
          match kw with
          | .cons b0 _ =>
            -- Fast skip for `def`/`theorem`/`abbrev`/`axiom`/`class`/`lemma`/`private`/`protected`/`@`
            if Nat.beq b0 100 || Nat.beq b0 116 || Nat.beq b0 97 || Nat.beq b0 99 ||
               Nat.beq b0 108 || Nat.beq b0 112 || Nat.beq b0 64 then none
            else commandNonDeclFn (commandStep fuel) kw ctx s
          | .nil => none
        match nonDeclRes with
        | some s' => s'
        | none =>
          -- Declaration with optional modifiers (`private`, `protected`, `noncomputable`, etc.)
          (declModifiersFn ctx s).bindState fun s =>
            bindPeek ctx s fun declTok? s =>
              match declTok? with
              | some (.atom _ dkw) =>
                match dkw with
                | .cons b0 rest =>
                  if Nat.beq b0 100 && Sym.beq rest (s% "ef") then parseValueDecl SyntaxKindF.defDecl ctx s
                  else if Nat.beq b0 116 && Sym.beq rest (s% "heorem") then parseValueDecl SyntaxKindF.theoremDecl ctx s
                  else if Nat.beq b0 115 && Sym.beq rest (s% "tructure") then parseStructureOrClassDecl SyntaxKindF.structureDecl ctx s
                  else if Nat.beq b0 105 then
                    if Sym.beq rest (s% "nductive") then parseInductiveDecl ctx s
                    else if Sym.beq rest (s% "nstance") then parseInstanceDecl ctx s
                    else s.mkUnexpectedError (s% "unexpected keyword at top level")
                  else if Nat.beq b0 97 then
                    if Sym.beq rest (s% "bbrev") then parseValueDecl SyntaxKindF.abbrevDecl ctx s
                    else if Sym.beq rest (s% "xiom") then parseAxiomDecl ctx s
                    else s.mkUnexpectedError (s% "unexpected keyword at top level")
                  else if Nat.beq b0 108 && Sym.beq rest (s% "emma") then parseValueDecl SyntaxKindF.theoremDecl ctx s
                  else if Nat.beq b0 111 && Sym.beq rest (s% "paque") then parseValueDecl SyntaxKindF.opaqueDecl ctx s
                  else if Nat.beq b0 99 && Sym.beq rest (s% "lass") then parseStructureOrClassDecl SyntaxKindF.classDecl ctx s
                  else s.mkUnexpectedError (s% "unexpected keyword at top level")
                | .nil => s.mkUnexpectedError (s% "unexpected keyword at top level")
              | _ => s.mkUnexpectedError (s% "expected declaration keyword after modifiers")
      | some (.ident _ _ (.str .anon word)) =>
        commandWordFn word ctx s
      | _ =>
        s.mkUnexpectedError (s% "expected top-level command")

def commandFn : ParserFn := commandStep parseFuel

/-! ## Module Parser & Dynamic Operator / Notation / Macro Registration -/

/-- Decode an optional `: prec` node into a `Nat` precedence. -/
def decodeOptPrec (optNode : Stx) (defaultPrec : Nat := 65) : Nat :=
  if Syntax.getNumArgs optNode < 2 then defaultPrec
  else
    let pNode := Syntax.getArg optNode 1
    if Syntax.isOfKindF pNode SyntaxKindF.numLit then
      (parseNatLiteralSym (Syntax.getAtomSym (Syntax.getArg pNode 0))).getD defaultPrec
    else
      let idSym := FName.toSym (Syntax.getIdF pNode)
      if Sym.beq idSym (s% "max") then maxPrec
      else if Sym.beq idSym (s% "arg") then argPrec
      else if Sym.beq idSym (s% "lead") then leadPrec
      else if Sym.beq idSym (s% "min") then 0
      else defaultPrec

/-- Monomorphic helpers for notation/macro decoding (zero `List.map`/`filterMap`/`filter` closures). -/
def mapNotationSyms : List Sym → List NotationItem
  | [] => []
  | s :: rest => .sym s :: mapNotationSyms rest

def collectNotationSyms : List NotationItem → List Sym
  | [] => []
  | .sym s :: rest => s :: collectNotationSyms rest
  | .var .. :: rest => collectNotationSyms rest

def collectNotationVarAntiquots : List NotationItem → List Stx
  | [] => []
  | .var vId _ :: rest =>
    Syntax.mkNodeListF SyntaxKindF.antiquotTerm [Syntax.mkSimpleAtomF (s% "$"), Syntax.mkSimpleIdentF vId] ::
      collectNotationVarAntiquots rest
  | .sym _ :: rest => collectNotationVarAntiquots rest

def collectMacroRules : List Stx → List MacroRule
  | [] => []
  | altStx :: rest =>
    if Syntax.isOfKindF altStx SyntaxKindF.matchAlt then
      let pats := Syntax.getArgs (Syntax.getArg altStx 1)
      let pat0 := Syntax.listGetD pats.toList 0 .missing
      let rhs  := Syntax.getArg altStx 3
      { pat := pat0, rhs } :: collectMacroRules rest
    else
      collectMacroRules rest

def stripSpaceBytes : Sym → Sym
  | .nil => .nil
  | .cons b bs => if isSpaceByte b then stripSpaceBytes bs else .cons b (stripSpaceBytes bs)

/-- Decode a `SyntaxKindF.notationDecl` or `SyntaxKindF.macroDecl` into `(Option NotationRule, List MacroRule)`. -/
def decodeNotationOrMacroDecl (cmd : Stx) : Option NotationRule × List MacroRule :=
  let k := Syntax.getKindF cmd
  let args := Syntax.getArgs cmd
  let kwStr := tokenText (Syntax.listGetD args.toList 0 .missing)
  if (k == SyntaxKindF.notationDecl && (kwStr == (s% "notation") || kwStr == (s% "syntax"))) ||
     (k == SyntaxKindF.macroDecl && kwStr == (s% "macro")) then
    let prec := decodeOptPrec (Syntax.listGetD args.toList 1 .missing) 65
    let itemsNode := Syntax.listGetD args.toList 2 .missing
    let rhsStx := Syntax.listGetD args.toList 4 .missing
    let rawItems := (Syntax.getArgs itemsNode).toList
    let rec buildItems : List Stx → Nat → List NotationItem
      | [], _ => []
      | it :: rest, idx =>
        let defaultVarPrec := if rest.isEmpty then prec else 0
        if Syntax.isOfKindF it SyntaxKindF.strLit then
          let strVal := Syntax.getAtomSym (Syntax.getArg it 0)
          let splitSyms := mapNotationSyms (splitNotationLiteral strVal)
          splitSyms ++ buildItems rest (idx + 1)
        else if Syntax.isOfKindF it SyntaxKindF.nullKind then
          let vId := Syntax.getIdF (Syntax.getArg it 0)
          let pNode := Syntax.getArg it 1
          let vPrec :=
            if Syntax.isOfKindF pNode SyntaxKindF.numLit then
              (parseNatLiteralSym (Syntax.getAtomSym (Syntax.getArg pNode 0))).getD defaultVarPrec
            else defaultVarPrec
          .var vId vPrec :: buildItems rest (idx + 1)
        else
          let id := Syntax.getIdF it
          let vId :=
            if kwStr == (s% "syntax") && (id == FName.simple (s% "term") || id == FName.simple (s% "ident")) then
              FName.mkNat (FName.simple (s% "_arg")) idx
            else id
          .var vId defaultVarPrec :: buildItems rest (idx + 1)
    let items := buildItems rawItems 0
    let syms := collectNotationSyms items
    let ruleName := FName.mkStr2 (s% "_notation") (Sym.intercalate (s% "_") syms)
    let nRule : NotationRule := { ruleName, prec, items, rhs := rhsStx }
    if kwStr == (s% "syntax") || Syntax.isMissing rhsStx then
      (some nRule, [])
    else
      let varAntiquots := collectNotationVarAntiquots items
      let patStx := Syntax.mkNodeListF SyntaxKindF.macroCall
        (Syntax.mkSimpleIdentF ruleName :: varAntiquots)
      (some nRule, [{ pat := patStx, rhs := rhsStx }])
  else if k == SyntaxKindF.macroDecl && kwStr == (s% "macro_rules") then
    let altsNode := Syntax.listGetD args.toList 1 .missing
    (none, collectMacroRules (Syntax.getArgs altsNode).toList)
  else
    (none, [])

/-- Update `IxParserEnv` when a `notationDecl` or `macroDecl` command is parsed. -/
def updateParserEnvFromCommand (env : IxParserEnv) (cmd : Stx) : IxParserEnv :=
  let k := Syntax.getKindF cmd
  if k == SyntaxKindF.notationDecl || k == SyntaxKindF.macroDecl then
    let args := Syntax.getArgs cmd
    let kwStr := tokenText (Syntax.listGetD args.toList 0 .missing)
    if kwStr == (s% "infixl") || kwStr == (s% "infixr") || kwStr == (s% "infix") ||
       kwStr == (s% "prefix") || kwStr == (s% "postfix") then
      let fixity : FixityKind :=
        if kwStr == (s% "infixr") then .infixr
        else if kwStr == (s% "infix") then .infixn
        else if kwStr == (s% "prefix") then .prefixOp
        else if kwStr == (s% "postfix") then .postfixOp
        else .infixl
      let prec := decodeOptPrec (Syntax.listGetD args.toList 1 .missing) 65
      let rawSym := match args[2]? with
        | some strNode =>
          match Syntax.getArg strNode 0 with
          | .atom _ s => stripSpaceBytes s
          | _ => .nil
        | none => .nil
      let target := match args[4]? with
        | some stx =>
          let id := Syntax.getIdF stx
          if FName.isAnonymous id then none else some id
        | none => none
      if rawSym.isEmpty then env
      else env.addOperator { symbol := rawSym, kind := SyntaxKindF.appTerm, fixity, prec, targetFn := target }
    else
      match (decodeNotationOrMacroDecl cmd).1 with
      | some nRule => env.addNotation nRule
      | none       => env
  else
    env

/-- Circuit-clean module parser loop returning `Option (Stx × IxParserEnv)` without
    pulling `ParserError.toString` / `lineCol` / `Nat.toDigitsCore` into the circuit closure. -/
def parseModuleLoopRaw (inputCtx : InputContext) (env : IxParserEnv) (s : ParserState)
    (revCmds : List Stx) : Nat → Option (Stx × IxParserEnv)
  | 0 => none
  | fuel + 1 =>
    let ctx : IxParserContext := { inputCtx, env, prec := 0 }
    if atEOI ctx s then
      some (Syntax.mkNodeListF SyntaxKindF.moduleKind revCmds.reverse, env)
    else
      let iniSz := s.stackSize
      let s' := commandFn ctx s
      match s'.errorMsg with
      | some _ => none
      | none =>
        let cmd := match s'.stxStack.rev with | x :: _ => x | [] => .missing
        let sClean := s'.shrinkStack iniSz
        if Syntax.isOfKindF cmd SyntaxKindF.notationDecl || Syntax.isOfKindF cmd SyntaxKindF.macroDecl then
          parseModuleLoopRaw inputCtx (updateParserEnvFromCommand env cmd) sClean (cmd :: revCmds) fuel
        else
          parseModuleLoopRaw inputCtx env sClean (cmd :: revCmds) fuel

/-- Circuit-clean entry point parsing a UTF-8 `Sym` (`ByteList`) without error formatting overhead. -/
def parseModuleBytesRaw (bytes : Sym) (env : IxParserEnv := defaultParserEnv) :
    Option (Stx × IxParserEnv) :=
  let inputCtx := InputContext.mkInputContextFromBytes bytes
  parseModuleLoopRaw inputCtx env (ParserState.init inputCtx.bytes) [] parseFuel

/-- Loop parsing top-level commands until EOI, accumulating `revCmds : List Stx` in $O(1)$
    per command (avoiding $O(N^2)$ `Array.push` / `List.concat` in the kernel) and updating
    `IxParserEnv` when notation commands occur. -/
def parseModuleLoop (inputCtx : InputContext) (env : IxParserEnv) (s : ParserState)
    (revCmds : List Stx) : Nat → Except String (Stx × IxParserEnv)
  | 0 => .error "parser fuel exhausted in module loop"
  | fuel + 1 =>
    s.bindState fun s =>
      let ctx : IxParserContext := { inputCtx, env, prec := 0 }
      if atEOI ctx s then
        .ok (Syntax.mkNodeListF SyntaxKindF.moduleKind revCmds.reverse, env)
      else
        let iniSz := s.stackSize
        (commandFn ctx s).bindState fun s' =>
          match s'.errorMsg with
          | some err => .error (ParserError.toString inputCtx err)
          | none =>
            let cmd := match s'.stxStack.rev with | x :: _ => x | [] => .missing
            let sClean := s'.shrinkStack iniSz
            if Syntax.isOfKindF cmd SyntaxKindF.notationDecl || Syntax.isOfKindF cmd SyntaxKindF.macroDecl then
              (updateParserEnvFromCommand env cmd).bindParserEnv fun env' =>
                parseModuleLoop inputCtx env' sClean (cmd :: revCmds) fuel
            else
              parseModuleLoop inputCtx env sClean (cmd :: revCmds) fuel

/-- Parse a complete `.ix` / `.lean` UTF-8 `Sym` into a `SyntaxKindF.moduleKind` AST
    and the resulting `IxParserEnv`. -/
def parseModuleBytesWithEnv (bytes : Sym) (env : IxParserEnv := defaultParserEnv) :
    Except String (Stx × IxParserEnv) :=
  let inputCtx := InputContext.mkInputContextFromBytes bytes
  parseModuleLoop inputCtx env (ParserState.init inputCtx.bytes) [] parseFuel

/-- Parse a complete `.ix` / `.lean` source string into a `SyntaxKindF.moduleKind` AST
    and the resulting `IxParserEnv`. 100% pure and deterministic (zero `IO`). -/
def parseModuleWithEnv (input : String) (_fileName : String := "<input>")
    (env : IxParserEnv := defaultParserEnv) : Except String (Stx × IxParserEnv) :=
  parseModuleBytesWithEnv (Sym.ofString input) env

/-- Parse a complete `.ix` / `.lean` source string into an `Stx` tree. -/
def parseModule (input : String) (fileName : String := "<input>")
    (env : IxParserEnv := defaultParserEnv) : Except String Stx :=
  match parseModuleWithEnv input fileName env with
  | .ok (stx, _) => .ok stx
  | .error e => .error e

/-- Substring check on raw UTF-8 `String` for banned `set_option` directives. -/
def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Check that source text does not enable `autoImplicit` or `relaxedAutoImplicit`
    (Pollack Defense 1: hard-ban). -/
def checkNoBannedAutoImplicitOption (src : String) : Except String Unit := do
  -- Normalize whitespace runs so `set_option   autoImplicit   true` is caught.
  let norm := String.intercalate " " (src.splitOn "\n" |>.flatMap (fun l =>
    l.splitOn "\r" |>.flatMap (fun l2 =>
      l2.splitOn "\t" |>.flatMap (fun l3 =>
        l3.splitOn " " |>.filter (!·.isEmpty)))))
  if containsSubstr norm "set_option autoImplicit true" then
    throw "Pollack Defense 1: `set_option autoImplicit true` is hard-banned"
  if containsSubstr norm "set_option relaxedAutoImplicit true" then
    throw "Pollack Defense 1: `set_option relaxedAutoImplicit true` is hard-banned"
  if containsSubstr norm "set_option autoImplicit 1" ||
     containsSubstr norm "set_option relaxedAutoImplicit 1" then
    throw "Pollack Defense 1: enabling autoImplicit/relaxedAutoImplicit is hard-banned"
  pure ()

/-- Strict Pollack-safe parser entrypoint: enforces `Sym.validateUtf8SourceSafe`
    (RFC 3629 UTF-8 + bidi/invisible/control ban) and rejects `set_option autoImplicit true` /
    `set_option relaxedAutoImplicit true` before parsing against `env`. -/
def parseModuleBytesStrict (bytes : Sym) (env : IxParserEnv := defaultParserEnv) :
    Except String (Stx × IxParserEnv) := do
  unless Sym.validateUtf8SourceSafe bytes do
    throw "Pollack Defense 2: invalid UTF-8 or banned bidi/invisible/control character in source"
  checkNoBannedAutoImplicitOption (Sym.toString bytes)
  parseModuleBytesWithEnv bytes env

end Ix.Frontend.Parser

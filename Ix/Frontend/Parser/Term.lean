/-
  Ix.Frontend.Parser.Term: Pure, total, fuel-bounded Pratt expression, binder,
  substructural mode attribute (`@[unique]`, `@[borrowed]`, `@[once]`, `@[erased]`,
  `@[shared]`, `let @[borrow]`), universe level,
  and tactic parser for the Ix Frontend.

  Every recursive grammar production is structurally recursive on `fuel : Nat`
  (compiled directly to `Nat.rec`, with zero `WellFounded.fix` or `partial`).
-/
module

public import Ix.Frontend.Parser.Basic

@[expose] public section

namespace Ix.Frontend.Parser

/-! ## Precedence Constants & Default Parser Environment -/

def maxPrec   : Nat := 1024
def argPrec   : Nat := 1023
def leadPrec  : Nat := 1022
def arrowPrec : Nat := 25

/-- All punctuation and operator tokens recognized by the default Ix lexer. -/
def defaultTokenSymbols : List Sym :=
  [(s% "("), (s% ")"), (s% "{"), (s% "}"), (s% "["), (s% "]"), (s% "⦃"), (s% "⦄"), (s% "{{"), (s% "}}"), (s% "⟨"), (s% "⟩"),
   (s% ":="), (s% "::"), (s% ":"), (s% ";"), (s% ","), (s% "."), (s% ".."), (s% "|"), (s% "@["), (s% "@"), (s% "_"),
   (s% "→"), (s% "->"), (s% "←"), (s% "<-"), (s% "↔"), (s% "<->"), (s% "↦"), (s% "=>"), (s% "<;>"), (s% "·"), (s% "∀"), (s% "∃"), (s% "λ"),
   (s% "+"), (s% "-"), (s% "*"), (s% "/"), (s% "%"), (s% "^"), (s% "++"),
   (s% "=="), (s% "!="), (s% "≠"), (s% "<="), (s% "≤"), (s% "<"), (s% ">="), (s% "≥"), (s% ">"), (s% "="),
   (s% "&&"), (s% "||"), (s% "∧"), (s% "/\\"), (s% "∨"), (s% "\\/"), (s% "¬"),
   (s% "|>"), (s% "<|"), (s% "$"), (s% "`("), (s% "`"),
   (s% "!"), (s% "~"), (s% "&"), (s% ".{")]

/-- Reserved keywords that cannot be parsed as plain identifiers unless escaped with `«...»`. -/
def defaultKeywords : List Sym :=
  [(s% "def"), (s% "abbrev"), (s% "theorem"), (s% "lemma"), (s% "axiom"), (s% "opaque"), (s% "instance"),
   (s% "inductive"), (s% "structure"), (s% "class"), (s% "where"), (s% "extending"), (s% "extends"), (s% "deriving"),
   (s% "mutual"), (s% "end"), (s% "namespace"), (s% "section"), (s% "open"), (s% "export"), (s% "variable"), (s% "universe"),
   (s% "import"), (s% "private"), (s% "protected"), (s% "noncomputable"), (s% "partial"), (s% "unsafe"),
   (s% "fun"), (s% "forall"), (s% "let"), (s% "have"), (s% "in"), (s% "if"), (s% "then"), (s% "else"), (s% "match"), (s% "with"),
   (s% "by"), (s% "calc"), (s% "Prop"), (s% "Type"), (s% "Sort"), (s% "sorry"), (s% "_")]

/-- Builtin binary infix operators with their precedences and associativities. -/
def defaultOperators : List OperatorSpec :=
  [ { symbol := (s% "^"),   kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 80, targetFn := some (FName.mkStr2 (s% "HPow") (s% "hPow")) }
  , { symbol := (s% "*"),   kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 70, targetFn := some (FName.mkStr2 (s% "HMul") (s% "hMul")) }
  , { symbol := (s% "/"),   kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 70, targetFn := some (FName.mkStr2 (s% "HDiv") (s% "hDiv")) }
  , { symbol := (s% "%"),   kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 70, targetFn := some (FName.mkStr2 (s% "HMod") (s% "hMod")) }
  , { symbol := (s% "::"),  kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 67, targetFn := some (FName.mkStr2 (s% "List") (s% "cons")) }
  , { symbol := (s% "+"),   kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 65, targetFn := some (FName.mkStr2 (s% "HAdd") (s% "hAdd")) }
  , { symbol := (s% "-"),   kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 65, targetFn := some (FName.mkStr2 (s% "HSub") (s% "hSub")) }
  , { symbol := (s% "++"),  kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 65, targetFn := some (FName.mkStr2 (s% "HAppend") (s% "hAppend")) }
  , { symbol := (s% "=="),  kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "BEq") (s% "beq")) }
  , { symbol := (s% "!="),  kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.simple (s% "bne")) }
  , { symbol := (s% "≠"),   kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.simple (s% "Ne")) }
  , { symbol := (s% "="),   kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.simple (s% "Eq")) }
  , { symbol := (s% "<="),  kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "LE") (s% "le")) }
  , { symbol := (s% "≤"),   kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "LE") (s% "le")) }
  , { symbol := (s% "<"),   kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "LT") (s% "lt")) }
  , { symbol := (s% ">="),  kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "GE") (s% "ge")) }
  , { symbol := (s% "≥"),   kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "GE") (s% "ge")) }
  , { symbol := (s% ">"),   kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "GT") (s% "gt")) }
  , { symbol := (s% "&&"),  kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 35, targetFn := some (FName.simple (s% "and")) }
  , { symbol := (s% "∧"),   kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 35, targetFn := some (FName.simple (s% "And")) }
  , { symbol := (s% "/\\"), kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 35, targetFn := some (FName.simple (s% "And")) }
  , { symbol := (s% "||"),  kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 30, targetFn := some (FName.simple (s% "or")) }
  , { symbol := (s% "∨"),   kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 30, targetFn := some (FName.simple (s% "Or")) }
  , { symbol := (s% "\\/"), kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 30, targetFn := some (FName.simple (s% "Or")) }
  , { symbol := (s% "↔"),   kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 20, targetFn := some (FName.simple (s% "Iff")) }
  , { symbol := (s% "<->"), kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 20, targetFn := some (FName.simple (s% "Iff")) }
  , { symbol := (s% "|>"),  kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 10, targetFn := none }
  , { symbol := (s% "<|"),  kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 10, targetFn := none }
  ]

/-- Strictly fold a list of keyword strings into a `Trie Bool`. -/
def ofKeywordsLoop : Trie Bool → List Sym → Trie Bool
  | t, [] => t
  | t, kw :: kws => ofKeywordsLoop (t.insert kw true) kws

/-- Build the default `IxParserEnv` with ZERO runtime trie/list construction!
    Default tokens, keywords, and builtin infix operators are dispatched in O(1) via `FastTables`;
    `tokens`, `keywords`, `operators`, and `notations` hold user-defined extensions only. -/
def defaultParserEnv : IxParserEnv :=
  { tokens := Trie.empty
    keywords := Trie.empty
    operators := []
    notations := [] }

/-- Register a new token in `IxParserEnv`. -/
def IxParserEnv.addToken (env : IxParserEnv) (sym : Sym) : IxParserEnv :=
  { env with tokens := env.tokens.insert sym sym }

def IxParserEnv.addOperator (env : IxParserEnv) (op : OperatorSpec) : IxParserEnv :=
  match env.addToken op.symbol with
  | ⟨tokens, keywords, operators, notations⟩ => ⟨tokens, keywords, op :: operators, notations⟩

/-- Single-byte delimiter brackets/separators that always form their own token. -/
def isSingleDelimByte (b : Nat) : Bool :=
  Nat.beq b 40 || Nat.beq b 41 || Nat.beq b 91 || Nat.beq b 93 ||
  Nat.beq b 123 || Nat.beq b 125 || Nat.beq b 44 || Nat.beq b 59

/-- Scan a run of operator/symbol bytes (non-space, non-ident, non-single-delimiter). -/
def scanSymRunBytes : Sym → Sym → Sym × Sym
  | .nil, revAcc => (.nil, Sym.reverse revAcc)
  | .cons b bs, revAcc =>
    if isSpaceByte b || isAsciiIdFirstByte b || isDigitByte b || isSingleDelimByte b then
      (.cons b bs, Sym.reverse revAcc)
    else
      scanSymRunBytes bs (.cons b revAcc)

/-- Split a notation string literal (e.g. `"my_add("` -> `["my_add", "("]`) into atomic lexer `Sym` tokens. -/
def splitNotationLiteralAux : Nat → Sym → List Sym → List Sym
  | 0, _, revToks => revToks.reverse
  | _, .nil, revToks => revToks.reverse
  | fuel + 1, .cons b bs, revToks =>
    if isSpaceByte b then
      splitNotationLiteralAux fuel bs revToks
    else if isSingleDelimByte b then
      splitNotationLiteralAux fuel bs ((.cons b .nil) :: revToks)
    else if isAsciiIdFirstByte b then
      let (rem, partSym, _) := scanIdentRestBytes parseFuel bs 0 (.cons b .nil)
      splitNotationLiteralAux fuel rem (partSym :: revToks)
    else
      let (rem, symBs) := scanSymRunBytes bs (.cons b .nil)
      splitNotationLiteralAux fuel rem (symBs :: revToks)

def splitNotationLiteral (s : Sym) : List Sym :=
  splitNotationLiteralAux (Nat.add (Sym.length s) 1) s []

/-- Monomorphic first-order helper: add symbol tokens of `NotationItem`s to `IxParserEnv`. -/
def addNotationItemTokens (env : IxParserEnv) : List NotationItem → IxParserEnv
  | [] => env
  | .sym s :: rest =>
    let env' := match s with
      | .cons b _ => if isAsciiIdFirstByte b then env else env.addToken s
      | .nil      => env
    addNotationItemTokens env' rest
  | .var .. :: rest => addNotationItemTokens env rest

/-- Register a `NotationRule` and all of its non-identifier symbol tokens in `IxParserEnv`. -/
def IxParserEnv.addNotation (env : IxParserEnv) (rule : NotationRule) : IxParserEnv :=
  let envWithToks := addNotationItemTokens env rule.items
  match envWithToks with
  | ⟨tokens, keywords, operators, notations⟩ =>
    ⟨tokens, keywords, operators, rule :: notations⟩

/-- Merge custom operators and notations from `imported` into `base`. -/
def IxParserEnv.merge (base imported : IxParserEnv) : IxParserEnv :=
  let env1 := imported.operators.foldr (fun op acc =>
    if acc.operators.any (fun o => o.symbol == op.symbol && o.fixity == op.fixity) then acc
    else acc.addOperator op) base
  imported.notations.foldr (fun rule acc =>
    if acc.notations.any (fun r => r.ruleName == rule.ruleName) then acc
    else acc.addNotation rule) env1

/-! ## Universe Level Parser (`levelFn`) -/

/-- Parse an atomic universe level: numeric literal, identifier, or `( level )`. -/
def levelAtomFn (levelRec : ParserFn) : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    match tok? with
    | some (.node _ k (.scons (.atom _ _) .snil)) =>
      if k == SyntaxKindF.numLit then
        tokenFn ctx s
      else
        s.mkUnexpectedError (s% "expected universe level")
    | some (.ident ..) =>
      tokenFn ctx s
    | some (.atom _ sym) =>
      if Sym.beq sym (s% "(") then
        (symbolFn (s% "(") ctx s).bindState fun s =>
          if s.hasError then s else
          let iniSz := s.stackSize
          (withPrecFn 0 levelRec ctx s).bindState fun s =>
            if s.hasError then s else
            let lvlStx := s.stxStack.back
            (symbolFn (s% ")") ctx s).bindState fun s =>
              if s.hasError then s else
              let s := s.shrinkStack (iniSz - 1)
              s.pushSyntax lvlStx
      else s.mkUnexpectedError (s% "expected universe level")
    | _ =>
      s.mkUnexpectedError (s% "expected universe level")

/-- Parse optional `+ k` universe level offset. -/
def levelTrailingAddFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% "+") then
      let iniSz := s.stackSize
      (symbolFn (s% "+") ctx s).bindState fun s =>
      (numLitFn ctx s).bindState fun s =>
        if s.hasError then s
        else s.mkTrailingNode SyntaxKindF.levelAdd iniSz 65
    else
s

/-- Parse a universe level atom followed by optional `+ k`. -/
def levelAtomWithAddFn (levelRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let st := levelAtomFn levelRec ctx s
  if st.hasError then st else levelTrailingAddFn ctx st

/-- First-order zero-or-more `levelAtomWithAddFn` loop for `max`/`imax`. -/
def manyLevelAtomAddLoop (levelRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := levelAtomWithAddFn levelRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyLevelAtomAddLoop levelRec ctx s' fuel

def many1LevelAtomAddFn (levelRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := levelAtomWithAddFn levelRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyLevelAtomAddLoop levelRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Parse a universe level expression (`0`, `u`, `u + 1`, `max u v`, `imax u v`),
    structurally recursive on `fuel : Nat`. -/
def levelStep : Nat → ParserFn
  | 0 => fun _ s => s.mkUnexpectedError (s% "parser fuel exhausted in universe level")
  | fuel + 1 => fun ctx s =>
    let levelRec := levelStep fuel
    bindPeek ctx s fun tok? s =>
      if tokIsWord (tok?) (s% "max") then
        let iniSz := s.stackSize
        (tokenFn ctx s).bindState fun s =>
        (many1LevelAtomAddFn levelRec ctx s).bindState fun s =>
          s.mkNode SyntaxKindF.levelMax iniSz
      else if tokIsWord (tok?) (s% "imax") then
        let iniSz := s.stackSize
        (tokenFn ctx s).bindState fun s =>
        (many1LevelAtomAddFn levelRec ctx s).bindState fun s =>
          s.mkNode SyntaxKindF.levelIMax iniSz
      else
        levelAtomWithAddFn levelRec ctx s

def levelFn : ParserFn := levelStep parseFuel

/-- First-order comma-separated `levelFn` loop for `.{u, v}`. -/
def sepByLevelCommaLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let sepIniSz := s.stackSize
    let sepIniPos := s.pos
    let sepIniBytes := s.remBytes
    let sSep := symbolFn (s% ",") ctx s
    if sSep.hasError then
      if Nat.beq sSep.pos sepIniPos then sSep.restore sepIniSz sepIniPos sepIniBytes else sSep
    else
      let sAfterSep := sSep.shrinkStack sepIniSz
      let sElem := levelFn ctx sAfterSep
      if sElem.hasError then sElem
      else sepByLevelCommaLoop ctx sElem fuel

def sepBy1LevelCommaFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := levelFn ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (sepByLevelCommaLoop ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Parse optional `.{u, v}` universe level arguments on an identifier. -/
def optUnivArgsFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% ".{") then
      let iniSz := s.stackSize
      (symbolFn (s% ".{") ctx s).bindState fun s =>
      (sepBy1LevelCommaFn ctx s).bindState fun s =>
      (symbolFn (s% "}") ctx s).bindState fun s =>
        if s.hasError then s else
        let lvls := s.stxStack.getD (iniSz + 1)
        let s := s.shrinkStack iniSz
        s.pushSyntax lvls
    else
      s.pushSyntax (Syntax.mkNullNodeF .snil)

/-! ## Substructural Mode Attribute Modifiers (`@[unique, borrowed]`, etc.) -/

/-- Extract a single-component word symbol from an identifier or atom token. -/
@[inline] def modeWordSym? (tok? : Option Stx) : Option (FSourceInfo × Sym) :=
  match tok? with
  | some (.ident info _ (.str .anon v)) => some (info, v)
  | some (.atom info v) => some (info, v)
  | _ => none

/-- Mode kind selector: 0 = binder, 1 = result, 2 = let, 3 = field. -/
def isAllowedModeKw (kind : Nat) (v : Sym) : Bool :=
  if Nat.beq kind 1 then
    Sym.beq v (s% "unique") || Sym.beq v (s% "borrowed")
  else if Nat.beq kind 3 then
    Sym.beq v (s% "shared") || Sym.beq v (s% "erased")
  else if Nat.beq kind 2 then
    Sym.beq v (s% "unique") || Sym.beq v (s% "borrowed") ||
    Sym.beq v (s% "once") || Sym.beq v (s% "erased") || Sym.beq v (s% "borrow")
  else
    Sym.beq v (s% "unique") || Sym.beq v (s% "borrowed") ||
    Sym.beq v (s% "once") || Sym.beq v (s% "erased") || Sym.beq v (s% "shared")

/-- Parse `kw₁, kw₂, ... ]` after `@[` has already been consumed.
    Pushes each validated mode keyword atom onto `s.stxStack`. -/
def modeAttrBodyLoop (kind : Nat) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "mode annotation list too long")
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match modeWordSym? tok? with
      | some (info, v) =>
        if isAllowedModeKw kind v then
          (tokenFn ctx s).bindState fun s =>
            let s := s.popSyntax
            let s := s.pushSyntax (Syntax.mkAtomF info v)
            bindPeek ctx s fun sep? s =>
              if tokIsAtom sep? (s% ",") then
                (tokenFn ctx s).bindState fun s =>
                  modeAttrBodyLoop kind ctx s.popSyntax fuel
              else if tokIsAtom sep? (s% "]") then
                (tokenFn ctx s).bindState fun s => s.popSyntax
              else
                s.mkUnexpectedError (s% "expected ',' or ']' in mode annotation")
        else
          s.mkUnexpectedError (s% "invalid mode annotation")
      | none =>
        s.mkUnexpectedError (s% "expected mode annotation keyword")

/-- Parse zero or more adjacent `@[m₁, ...]` blocks (allowing arbitrary whitespace/newlines
    around `@[`, `,`, `]`, and keywords). When `atomicFirst` is true, an invalid first block
    restores state silently (used for statement-level structure fields before `@[attr] def`). -/
def modeAttrBlocksLoop (kind : Nat) (atomicFirst : Bool)
    (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      if tokIsAtom tok? (s% "@[") then
        let iniSz := s.stackSize
        let iniPos := s.pos
        let iniBytes := s.remBytes
        let s1 := (tokenFn ctx s).popSyntax
        let s2 := modeAttrBodyLoop kind ctx s1 16
        if s2.hasError then
          if atomicFirst then s2.restore iniSz iniPos iniBytes else s2
        else
          modeAttrBlocksLoop kind false ctx s2 fuel
      else
        s

/-- Validate pushed mode keyword atoms against Ixon v5 mode combination rules. -/
def validateModeAtomList : List Stx → Bool → Bool → Bool → Bool → Bool → Bool → Option Sym
  | [], hasU, hasB, hasO, hasE, hasBrw, hasSh =>
    if hasBrw && (hasU || hasB || hasO || hasE || hasSh) then
      some (s% "@[borrow] cannot be combined with other mode annotations")
    else if hasE && (hasU || hasB || hasO || hasSh) then
      some (s% "@[erased] cannot be combined with other mode annotations")
    else if hasSh && (hasU || hasB || hasO) then
      some (s% "@[shared] cannot be combined with other mode annotations")
    else if hasO && hasU then
      some (s% "@[once] cannot be combined with @[unique]")
    else none
  | a :: rest, hasU, hasB, hasO, hasE, hasBrw, hasSh =>
    let v := Syntax.getAtomSym a
    if Sym.beq v (s% "unique") then
      if hasU then some (s% "duplicate @[unique] mode annotation")
      else validateModeAtomList rest true hasB hasO hasE hasBrw hasSh
    else if Sym.beq v (s% "borrowed") then
      if hasB then some (s% "duplicate @[borrowed] mode annotation")
      else validateModeAtomList rest hasU true hasO hasE hasBrw hasSh
    else if Sym.beq v (s% "once") then
      if hasO then some (s% "duplicate @[once] mode annotation")
      else validateModeAtomList rest hasU hasB true hasE hasBrw hasSh
    else if Sym.beq v (s% "erased") then
      if hasE then some (s% "duplicate @[erased] mode annotation")
      else validateModeAtomList rest hasU hasB hasO true hasBrw hasSh
    else if Sym.beq v (s% "borrow") then
      if hasBrw then some (s% "duplicate @[borrow] mode annotation")
      else validateModeAtomList rest hasU hasB hasO hasE true hasSh
    else if Sym.beq v (s% "shared") then
      if hasSh then some (s% "duplicate @[shared] mode annotation")
      else validateModeAtomList rest hasU hasB hasO hasE hasBrw true
    else
      validateModeAtomList rest hasU hasB hasO hasE hasBrw hasSh

/-- Build and validate a `nodeKind` mode-prefix node from `modeAttrBlocksLoop`. -/
def modePrefixFn (kind : Nat) (nodeKind : FName) (atomicFirst : Bool := false) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    (modeAttrBlocksLoop kind atomicFirst ctx s 8).bindState fun s =>
      if s.hasError then s else
      let sNode := s.mkNode nodeKind iniSz
      let node := sNode.stxStack.back
      match validateModeAtomList (Syntax.getArgs node).toList false false false false false false with
      | none => sNode
      | some msg => sNode.mkUnexpectedError msg

/-- Parse an optional binder mode prefix (`@[unique]`, `@[borrowed]`, `@[once]`, `@[erased]`, `@[shared]`,
    comma-separated or adjacent blocks) into a `SyntaxKindF.binderPrefix` node. -/
def binderPrefixFn : ParserFn := modePrefixFn 0 SyntaxKindF.binderPrefix false

/-- Parse an optional result/value mode prefix (`@[unique]`, `@[borrowed]`)
    into a `SyntaxKindF.valuePrefix` node. -/
def valuePrefixFn : ParserFn := modePrefixFn 1 SyntaxKindF.valuePrefix false

/-- Parse an optional `let` mode prefix (`@[unique]`, `@[borrowed]`, `@[once]`, `@[erased]`, `@[borrow]`)
    into a `SyntaxKindF.binderPrefix` node. -/
def letPrefixFn : ParserFn := modePrefixFn 2 SyntaxKindF.binderPrefix false

/-- Parse an optional structure field mode prefix (`@[shared]`, `@[erased]`)
    into a `SyntaxKindF.binderPrefix` node. When `atomicFirst` is true, non-field `@[...]`
    attributes (such as `@[no_rc]`) backtrack cleanly. -/
def fieldPrefixFn (atomicFirst : Bool := false) : ParserFn :=
  modePrefixFn 3 SyntaxKindF.binderPrefix atomicFirst

def decodeContractPrefixLoop (acc : ParsedBinderContract) : List Stx → ParsedBinderContract
  | [] => acc
  | arg :: rest =>
    let sym := Syntax.getAtomSym arg
    let acc' :=
      if Sym.beq sym (s% "erased") then { acc with uses := some .erased }
      else if Sym.beq sym (s% "once") then { acc with uses := some .linear }
      else if Sym.beq sym (s% "unique") then { acc with owned := some .unique }
      else if Sym.beq sym (s% "borrowed") then { acc with locality := some .local }
      else if Sym.beq sym (s% "borrow") then { acc with locality := some .local, isBorrow := true }
      else if Sym.beq sym (s% "shared") then { acc with owned := some .shared }
      else acc
    decodeContractPrefixLoop acc' rest

/-- Decode a `SyntaxKindF.binderPrefix` or `SyntaxKindF.valuePrefix` syntax node
    into a `ParsedBinderContract`. -/
def decodeContractPrefix (stx : Stx) : ParsedBinderContract :=
  decodeContractPrefixLoop {} (Syntax.getArgs stx).toList

/-- Merge two `ParsedBinderContract`s (e.g., binder-level prefix and domain-type prefix). -/
def mergeParsedContracts (a b : ParsedBinderContract) : ParsedBinderContract :=
  { uses     := match b.uses with | some u => some u | none => a.uses
    owned    := match b.owned with | some o => some o | none => a.owned
    locality := match b.locality with | some l => some l | none => a.locality
    isBorrow := a.isBorrow || b.isBorrow }

/-! ## Binders, Tactics, and Pratt Expression Grammar -/

/-- Parse an identifier or `_` binder name. -/
def binderIdentFn : ParserFn :=
  orelseFn identFn (symbolFn (s% "_"))

/-- First-order zero-or-more `binderIdentFn` loop. -/
def manyBinderIdentLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := binderIdentFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyBinderIdentLoop ctx s' fuel

def manyBinderIdentFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyBinderIdentLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Parse one or more binder names (`x y _`). -/
def binderIdentsFn : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let s1 := binderIdentFn ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyBinderIdentLoop ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order same-line `binderIdentFn`. -/
def sameLineBinderIdentFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let (t?, s) := peekToken ctx s
  match t? with
  | some tok =>
    if hasLeadingNewline tok then s.mkUnexpectedError (s% "newline after tactic binder")
    else binderIdentFn ctx s
  | none => s.mkUnexpectedError (s% "end of tactic binder")

def manySameLineBinderIdentLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := sameLineBinderIdentFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manySameLineBinderIdentLoop ctx s' fuel

def manySameLineBinderIdentFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manySameLineBinderIdentLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Monomorphic first-order operator lookups (zero closures / zero `List.find?` pollution). -/
def findInfixOpLoop (sym : Sym) (minPrec : Nat) : List OperatorSpec → Option OperatorSpec
  | [] => none
  | op :: rest =>
    if Nat.ble minPrec op.prec && op.symbol == sym &&
       (op.fixity == .infixl || op.fixity == .infixr || op.fixity == .infixn) then
      some op
    else
      findInfixOpLoop sym minPrec rest

def findInfixOp? (env : IxParserEnv) (sym : Sym) (minPrec : Nat) : Option OperatorSpec :=
  match env.operators with
  | [] => lookupDefaultInfixOp? sym minPrec
  | ops =>
    match findInfixOpLoop sym minPrec ops with
    | some op => some op
    | none => lookupDefaultInfixOp? sym minPrec

def findPrefixOpLoop (sym : Sym) : List OperatorSpec → Option OperatorSpec
  | [] => none
  | op :: rest =>
    if op.fixity == .prefixOp && op.symbol == sym then some op
    else findPrefixOpLoop sym rest

def findPrefixOp? (env : IxParserEnv) (sym : Sym) : Option OperatorSpec :=
  findPrefixOpLoop sym env.operators

def findPostfixOpLoop (sym : Sym) (minPrec : Nat) : List OperatorSpec → Option OperatorSpec
  | [] => none
  | op :: rest =>
    if op.fixity == .postfixOp && Nat.ble minPrec op.prec && op.symbol == sym then some op
    else findPostfixOpLoop sym minPrec rest

def findPostfixOp? (env : IxParserEnv) (sym : Sym) (minPrec : Nat) : Option OperatorSpec :=
  findPostfixOpLoop sym minPrec env.operators

def hasNonPrefixOpLoop (sym : Sym) : List OperatorSpec → Bool
  | [] => false
  | op :: rest =>
    if op.symbol == sym && op.fixity != .prefixOp then true
    else hasNonPrefixOpLoop sym rest

def notationItemsHasSym (sym : Sym) : List NotationItem → Bool
  | [] => false
  | .sym s :: rest => if s == sym then true else notationItemsHasSym sym rest
  | .var .. :: rest => notationItemsHasSym sym rest

def hasNonLeadNotationSymLoop (sym : Sym) : List NotationRule → Bool
  | [] => false
  | r :: rest =>
    let hit := match r.items with
      | _ :: tail => notationItemsHasSym sym tail
      | [] => false
    if hit then true else hasNonLeadNotationSymLoop sym rest

def hasLeadNotationSymLoop (sym : Sym) : List NotationRule → Bool
  | [] => false
  | r :: rest =>
    let hit := match r.items with
      | .sym s :: _ => s == sym
      | _ => false
    if hit then true else hasLeadNotationSymLoop sym rest

/-- True if `sym` appears only as a non-leading delimiter in `env.notations` (so it cannot start an argument). -/
def isNonLeadingNotationSym (env : IxParserEnv) (sym : Sym) : Bool :=
  match env.notations with
  | [] => false
  | nots => hasNonLeadNotationSymLoop sym nots && !hasLeadNotationSymLoop sym nots

/-- True if `sym` is a relational operator allowed in a bounded quantifier binder (`∀ x > 0, ...`). -/
def isBinderRelOp (sym : Sym) : Bool :=
  sym == (s% ">") || sym == (s% "<") || sym == (s% "≥") || sym == (s% ">=") ||
  sym == (s% "≤") || sym == (s% "<=") || sym == (s% "≠") || sym == (s% "!=")

/-- Check if a token can start a function argument in juxtaposition `f a`. -/
def canStartArg (env : IxParserEnv) : Stx → Bool
  | .ident _ _ (.str .anon w) =>
    if Sym.beq w (s% "from") then false else !isNonLeadingNotationSym env .nil
  | .ident .. => !isNonLeadingNotationSym env .nil
  | .node _ k _ =>
    k == SyntaxKindF.numLit || k == SyntaxKindF.strLit ||
    k == SyntaxKindF.charLit || k == SyntaxKindF.hashRef
  | .atom _ sym =>
    match env.operators, env.notations with
    | [], [] => defaultCanStartArgAtom sym
    | _, _ =>
      if defaultCanStartArgAtom sym then
        !(isNonLeadingNotationSym env sym || hasNonPrefixOpLoop sym env.operators)
      else
        false
  | .missing => false
  | .snil | .scons .. => false

/-- Parse an explicit binder `(@[erased] x y : A)` or `(x : A)` or bounded `(x > 0)` or `(x)`. -/
def explicitBinderFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    (symbolFn (s% "(") ctx s).bindState fun s =>
      if s.hasError then s else
      let s := s.popSyntax
      (binderPrefixFn ctx s).bindState fun s =>
        if s.hasError then s else
        (binderIdentsFn ctx s).bindState fun s =>
          if s.hasError then s else
          bindPeek ctx s fun tok? s =>
            let sAfterTy := match tok? with
              | some (.atom _ sym) =>
                if Sym.beq sym (s% ":") then
                  (symbolFn (s% ":") ctx s).bindState fun s =>
                    let s := s.popSyntax
                    let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                    withPrecFn 0 termRec ctx s
                else if isBinderRelOp sym then
                  (tokenFn ctx s).bindState fun s =>
                    let opTok := s.stxStack.back
                    let s := s.popSyntax
                    (withPrecFn 0 termRec ctx s).bindState fun s =>
                      if s.hasError then s else
                      let rhsStx := s.stxStack.back
                      let s := s.popSyntax
                      let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                      s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.binOpTerm [Syntax.mkSimpleAtomF (s% "_bound"), opTok, rhsStx])
                else
                  let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                  s.pushSyntax (Syntax.mkNullNodeF .snil)
              | _ =>
                let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                s.pushSyntax (Syntax.mkNullNodeF .snil)
            sAfterTy.bindState fun s =>
              if s.hasError then s else
              (symbolFn (s% ")") ctx s).bindState fun s =>
                if s.hasError then s else
                (s.popSyntax).mkNode SyntaxKindF.explicitBinder iniSz

/-- Parse an implicit binder `{@[erased] α β : Type}` or `{α β}`. -/
def implicitBinderFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    (symbolFn (s% "{") ctx s).bindState fun s =>
      if s.hasError then s else
      let s := s.popSyntax
      (binderPrefixFn ctx s).bindState fun s =>
        if s.hasError then s else
        (binderIdentsFn ctx s).bindState fun s =>
          if s.hasError then s else
          bindPeek ctx s fun tok? s =>
            let sAfterTy :=
              if tokIsAtom (tok?) (s% ":") then
                (symbolFn (s% ":") ctx s).bindState fun s =>
                  let s := s.popSyntax
                  let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                  withPrecFn 0 termRec ctx s
              else
                let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                s.pushSyntax (Syntax.mkNullNodeF .snil)
            sAfterTy.bindState fun s =>
              if s.hasError then s else
              (symbolFn (s% "}") ctx s).bindState fun s =>
                if s.hasError then s else
                (s.popSyntax).mkNode SyntaxKindF.implicitBinder iniSz

/-- Parse a strict-implicit binder `⦃x : A⦄` or `{{x : A}}`. -/
def strictImplicitBinderFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    bindPeek ctx s fun tok? s =>
      let closeSym :=
        if tokIsAtom (tok?) (s% "{{") then (s% "}}")
        else (s% "⦄")
      let openSym := if closeSym == (s% "}}") then (s% "{{") else (s% "⦃")
      (symbolFn openSym ctx s).bindState fun s =>
        if s.hasError then s else
        let s := s.popSyntax
        (binderPrefixFn ctx s).bindState fun s =>
          if s.hasError then s else
          (binderIdentsFn ctx s).bindState fun s =>
            if s.hasError then s else
            bindPeek ctx s fun tok? s =>
              let sAfterTy :=
                if tokIsAtom (tok?) (s% ":") then
                  (symbolFn (s% ":") ctx s).bindState fun s =>
                    let s := s.popSyntax
                    let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                    withPrecFn 0 termRec ctx s
                else
                  let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                  s.pushSyntax (Syntax.mkNullNodeF .snil)
              sAfterTy.bindState fun s =>
                if s.hasError then s else
                (symbolFn closeSym ctx s).bindState fun s =>
                  if s.hasError then s else
                  (s.popSyntax).mkNode SyntaxKindF.strictImplicitBinder iniSz

/-- Parse an instance-implicit binder `[@[once] inst : Add α]` or `[@[borrowed] Add α]`. -/
def instBinderFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    (symbolFn (s% "[") ctx s).bindState fun s =>
      if s.hasError then s else
      let namedAttempt : ParserFn := fun c st =>
        (binderPrefixFn c st).bindState fun st =>
          if st.hasError then st else
          (binderIdentFn c st).bindState fun st =>
            if st.hasError then st else
            (symbolFn (s% ":") c st).bindState fun st =>
              if st.hasError then st else
              let st := st.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
              withPrecFn 0 termRec c st
      let anonAttempt : ParserFn := fun c st =>
        (binderPrefixFn c st).bindState fun st =>
          if st.hasError then st else
          let st := st.pushSyntax (Syntax.mkSimpleIdentF FName.anon)
          let st := st.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
          withPrecFn 0 termRec c st
      (tryOrElseFn namedAttempt anonAttempt ctx s).bindState fun s =>
        if s.hasError then s else
        (symbolFn (s% "]") ctx s).bindState fun s =>
          if s.hasError then s else
          let bPref := s.stxStack.getD (iniSz + 1)
          let idStx := s.stxStack.getD (iniSz + 2)
          let (vPref, ty) :=
            if Nat.beq s.stackSize (iniSz + 7) then
              (s.stxStack.getD (iniSz + 4), s.stxStack.getD (iniSz + 5))
            else
              (s.stxStack.getD (iniSz + 3), s.stxStack.getD (iniSz + 4))
          let s := s.shrinkStack iniSz
          s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.instBinder [bPref, Syntax.mkNodeListF SyntaxKindF.nullKind [idStx], vPref, ty])

/-- Parse any bracketed binder `(...)`, `{...}`, `⦃...⦄`, `[...]`. -/
def bracketedBinderFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% "(") then explicitBinderFn termRec ctx s
    else if tokIsAtom (tok?) (s% "{") then implicitBinderFn termRec ctx s
    else if tokIsAtom (tok?) (s% "⦃") || tokIsAtom (tok?) (s% "{{") then strictImplicitBinderFn termRec ctx s
    else if tokIsAtom (tok?) (s% "[") then instBinderFn termRec ctx s
    else
s.mkUnexpectedError (s% "expected binder")

/-- Parse a `fun` / `forall` binder: either a bracketed binder or an unparenthesized identifier `x`. -/
def simpleOrBracketedBinderFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% "(") || tokIsAtom (tok?) (s% "{") || tokIsAtom (tok?) (s% "⦃") || tokIsAtom (tok?) (s% "{{") || tokIsAtom (tok?) (s% "[") then
      bracketedBinderFn termRec ctx s
    else
      let iniSz := s.stackSize
      (binderIdentFn ctx s).bindState fun s =>
        if s.hasError then s else
        let idStx := s.stxStack.back
        let s := s.shrinkStack iniSz
        let emptyPref := Syntax.mkNodeF SyntaxKindF.binderPrefix .snil
        let emptyVPref := Syntax.mkNodeF SyntaxKindF.valuePrefix .snil
        s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.explicitBinder
          [emptyPref, Syntax.mkNodeListF SyntaxKindF.nullKind [idStx], emptyVPref, Syntax.mkNullNodeF .snil])

/-- First-order zero-or-more `bracketedBinderFn` loop. -/
def manyBracketedBinderLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) :
    Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := bracketedBinderFn termRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyBracketedBinderLoop termRec ctx s' fuel

def manyBracketedBinderFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyBracketedBinderLoop termRec ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

def many1BracketedBinderFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := bracketedBinderFn termRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyBracketedBinderLoop termRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order zero-or-more `simpleOrBracketedBinderFn` loop. -/
def manySimpleOrBracketedBinderLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) :
    Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := simpleOrBracketedBinderFn termRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manySimpleOrBracketedBinderLoop termRec ctx s' fuel

def manySimpleOrBracketedBinderFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manySimpleOrBracketedBinderLoop termRec ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

def many1SimpleOrBracketedBinderFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := simpleOrBracketedBinderFn termRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manySimpleOrBracketedBinderLoop termRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order comma-separated `withPrecFn 0 termRec` loop. -/
def sepByTermCommaLoop (termRec : ParserFn) (allowTrailing : Bool) (ctx : IxParserContext) (s : ParserState) :
    Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let sepIniSz := s.stackSize
    let sepIniPos := s.pos
    let sepIniBytes := s.remBytes
    let sSep := symbolFn (s% ",") ctx s
    if sSep.hasError then
      if Nat.beq sSep.pos sepIniPos then sSep.restore sepIniSz sepIniPos sepIniBytes else sSep
    else
      let sAfterSep := sSep.shrinkStack sepIniSz
      let pIniSz := sAfterSep.stackSize
      let pIniPos := sAfterSep.pos
      let pIniBytes := sAfterSep.remBytes
      let sElem := withPrecFn 0 termRec ctx sAfterSep
      if sElem.hasError then
        if allowTrailing && Nat.beq sElem.pos pIniPos then
          sElem.restore pIniSz pIniPos pIniBytes
        else
          sElem
      else
        sepByTermCommaLoop termRec allowTrailing ctx sElem fuel

def sepBy1TermCommaFn (termRec : ParserFn) (allowTrailing : Bool) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := withPrecFn 0 termRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (sepByTermCommaLoop termRec allowTrailing ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

def sepByTermCommaFn (termRec : ParserFn) (allowTrailing : Bool) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s1 := withPrecFn 0 termRec ctx s
  if s1.hasError then
    if Nat.beq s1.pos iniPos then (s1.restore iniSz iniPos iniBytes).mkNode SyntaxKindF.nullKind iniSz
    else s1.mkNode SyntaxKindF.nullKind iniSz
  else
    (sepByTermCommaLoop termRec allowTrailing ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- True if `tok?` starts a sibling `·` / `case` focus block (used to end a focused tactic sequence). -/
def isFocusOrCaseToken (tok? : Option Stx) : Bool :=
  tokIsAtom tok? (s% "·") || tokIsAtom tok? (s% ".") || tokIsWord tok? (s% "case")

/-- First-order `rcases` pattern atom and comma/bar loops. -/
def sepByRcasesPatCommaLoop (patRec : ParserFn)
    (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let sepIniSz := s.stackSize
    let sepIniPos := s.pos
    let sepIniBytes := s.remBytes
    let sSep := symbolFn (s% ",") ctx s
    if sSep.hasError then
      if Nat.beq sSep.pos sepIniPos then sSep.restore sepIniSz sepIniPos sepIniBytes else sSep
    else
      let sAfterSep := sSep.shrinkStack sepIniSz
      let pIniSz := sAfterSep.stackSize
      let pIniPos := sAfterSep.pos
      let pIniBytes := sAfterSep.remBytes
      let sElem := patRec ctx sAfterSep
      if sElem.hasError then
        if Nat.beq sElem.pos pIniPos then sElem.restore pIniSz pIniPos pIniBytes else sElem
      else
        sepByRcasesPatCommaLoop patRec ctx sElem fuel

def rcasesPatAtomFn (patRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun tok? st =>
    let iniSz := st.stackSize
    if tokIsAtom (tok?) (s% "_") then
      (tokenFn ctx st).mkNode SyntaxKindF.rcasesPatWildcard iniSz
    else if tokIsWord (tok?) (s% "rfl") || tokIsAtom (tok?) (s% "rfl") then
      (tokenFn ctx st).mkNode SyntaxKindF.rcasesPatRfl iniSz
    else if tokIsAtom (tok?) (s% "⟨") then
      let st := symbolFn (s% "⟨") ctx st
      if st.hasError then st else
      let st := st.popSyntax
      let eIniSz := st.stackSize
      let eIniPos := st.pos
      let eIniChars := st.remBytes
      let st1 := patRec ctx st
      let st :=
        if st1.hasError then
          if Nat.beq st1.pos eIniPos then (st1.restore eIniSz eIniPos eIniChars).mkNode SyntaxKindF.nullKind eIniSz
          else st1.mkNode SyntaxKindF.nullKind eIniSz
        else
          (sepByRcasesPatCommaLoop patRec ctx st1 parseFuel).mkNode SyntaxKindF.nullKind eIniSz
      if st.hasError then st else
      let st := symbolFn (s% "⟩") ctx st
      if st.hasError then st else
      (st.popSyntax).mkNode SyntaxKindF.rcasesPatTuple iniSz
    else if tokIsAtom (tok?) (s% "(") then
      let st := symbolFn (s% "(") ctx st
      if st.hasError then st else
      let st := st.popSyntax
      let eIniSz := st.stackSize
      let st1 := patRec ctx st
      let st :=
        if st1.hasError then st1.mkNode SyntaxKindF.nullKind eIniSz
        else (sepByRcasesPatCommaLoop patRec ctx st1 parseFuel).mkNode SyntaxKindF.nullKind eIniSz
      if st.hasError then st else
      let itemsNode := st.stxStack.back
      let st := symbolFn (s% ")") ctx st
      if st.hasError then st else
      let st := st.shrinkStack iniSz
      let items := Syntax.getArgs itemsNode
      if items.size == 1 then st.pushSyntax (items.getD 0 .missing)
      else st.pushSyntax (Syntax.mkNodeListF SyntaxKindF.rcasesPatTuple [itemsNode])
    else if tokIsIdent (tok?) then
      (identFn ctx st).mkNode SyntaxKindF.rcasesPatIdent iniSz
    else
      st.mkUnexpectedError (s% "expected rcases pattern ('_', 'rfl', identifier, '⟨...⟩', or '(...)')")

def sepByRcasesPatAltLoop (patRec : ParserFn)
    (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let sepIniSz := s.stackSize
    let sepIniPos := s.pos
    let sepIniBytes := s.remBytes
    let sSep := symbolFn (s% "|") ctx s
    if sSep.hasError then
      if Nat.beq sSep.pos sepIniPos then sSep.restore sepIniSz sepIniPos sepIniBytes else sSep
    else
      let sAfterSep := sSep.shrinkStack sepIniSz
      let sElem := rcasesPatAtomFn patRec ctx sAfterSep
      if sElem.hasError then sElem
      else sepByRcasesPatAltLoop patRec ctx sElem fuel

/-- Parse a recursive `rcases` / `obtain` / `rintro` pattern (`rcasesPat`),
    structurally recursive on `patFuel : Nat`. -/
def rcasesPatStep (allowAlt : Bool) : Nat → ParserFn
  | 0 => fun _ s => s.mkUnexpectedError (s% "parser fuel exhausted in rcases pattern")
  | patFuel + 1 => fun ctx s =>
    let patRec := rcasesPatStep true patFuel
    if !allowAlt then
      rcasesPatAtomFn patRec ctx s
    else
      let iniSz := s.stackSize
      let s1 := rcasesPatAtomFn patRec ctx s
      let s :=
        if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
        else (sepByRcasesPatAltLoop patRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz
      if s.hasError then s else
      let altsNode := s.stxStack.back
      let alts := Syntax.getArgs altsNode
      if alts.size == 1 then
        let s := s.shrinkStack iniSz
        s.pushSyntax (alts.getD 0 .missing)
      else
        s.mkNode SyntaxKindF.rcasesPatAlt iniSz

/-- Parse a single `calc` step (`lhs op rhs := proof` or `_ op rhs := proof`).
    Produces `SyntaxKindF.calcStep #[relTerm, ":=", proofTerm]`, where `relTerm` is
    a `SyntaxKindF.binOpTerm #[lhsOrHole, opAtom, rhs]`. -/
def calcStepFn (termRec : ParserFn) (isFirst : Bool) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  bindPeek ctx s fun tok? s =>
    match tok? with
    | none => s.mkUnexpectedError (s% "end of calc block")
    | some tok =>
      let startsWithUnderscore :=
        if stxIsAtom (tok) (s% "_") then true
        else false
      if !isFirst && !hasLeadingNewline tok && !startsWithUnderscore then
        s.mkUnexpectedError (s% "end of calc block")
      else
        let parseRel : ParserFn := fun c st =>
          if startsWithUnderscore then
            let relSz := st.stackSize
            let hSz := st.stackSize
            (symbolFn (s% "_") c st).bindState fun st =>
              let st := st.mkNode SyntaxKindF.holeTerm hSz
              bindPeek c st fun opTok? st =>
                match opTok? with
                | some (.atom _ opSym) =>
                  if opSym == (s% ":=") then
                    st.mkUnexpectedError (s% "expected relation operator after '_' in calc step")
                  else
                    (tokenFn c st).bindState fun st =>
                    (withPrecFn 51 termRec c st).bindState fun st =>
                      if st.hasError then st else
                      st.mkNode SyntaxKindF.binOpTerm relSz
                | _ =>
                  st.mkUnexpectedError (s% "expected relation operator after '_' in calc step")
          else
            withPrecFn 0 termRec c st
        (parseRel ctx s).bindState fun s =>
          if s.hasError then s else
          (symbolFn (s% ":=") ctx s).bindState fun s =>
            if s.hasError then s else
            (withPrecFn 0 termRec ctx s).bindState fun s =>
              if s.hasError then s else
              s.mkNode SyntaxKindF.calcStep iniSz

/-- First-order zero-or-more `calcStepFn termRec false` loop. -/
def manyCalcStepLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := calcStepFn termRec false ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyCalcStepLoop termRec ctx s' fuel

/-- Parse one or more `calc` steps into a `nullKind` array node. -/
def calcStepsFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let s := calcStepFn termRec true ctx s
  if s.hasError then s else
  let s := manyCalcStepLoop termRec ctx s parseFuel
  s.mkNode SyntaxKindF.nullKind iniSz

/-- Extract the surface string of a token (`.atom` or single-component `.ident`) for notation matching. -/
def tokenText : Stx → Sym
  | .atom _ s => s
  | .ident _ _ (.str .anon s) => s
  | _ => (s% "")

/-- Match a sequence of `NotationItem`s after the trigger token, accumulating captured variable `Syntax` nodes. -/
def matchNotationItems (termRec : ParserFn) :
    List NotationItem → List Stx → IxParserContext → ParserState → Option (List Stx × ParserState)
  | [], revArgs, _, s => some (revArgs.reverse, s)
  | .sym expected :: rest, revArgs, ctx, s =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | some tok =>
        if tokenText tok == expected then
          let s := tokenFn ctx s
          if s.hasError then none
          else
            let s := s.popSyntax
            matchNotationItems termRec rest revArgs ctx s
        else none
      | none => none
  | .var _ varPrec :: rest, revArgs, ctx, s =>
    let iniSz := s.stackSize
    let s' := withPrecFn varPrec termRec ctx s
    if s'.hasError then none
    else
      let argStx := s'.stxStack.back
      let s' := s'.shrinkStack iniSz
      matchNotationItems termRec rest (argStx :: revArgs) ctx s'

/-- Try matching leading `NotationRule`s whose first item is `.sym firstSym` matching `tokText`. -/
def tryLeadNotationRules (termRec : ParserFn) (tokText : Sym) :
    List NotationRule → IxParserContext → ParserState → Option ParserState
  | [], _, _ => none
  | rule :: rest, ctx, s =>
    match rule.items with
    | .sym firstSym :: remItems =>
      if firstSym == tokText then
        let iniSz := s.stackSize
        let iniPos := s.pos
        let iniBytes := s.remBytes
        let s1 := (tokenFn ctx s).popSyntax
        match matchNotationItems termRec remItems [] ctx s1 with
        | some (capturedArgs, s2) =>
          let nodeArgs := Syntax.mkSimpleIdentF rule.ruleName :: capturedArgs
          let callNode := Syntax.mkNodeListF SyntaxKindF.macroCall nodeArgs
          some (s2.pushSyntax callNode)
        | none =>
          tryLeadNotationRules termRec tokText rest ctx (s.restore iniSz iniPos iniBytes)
      else
        tryLeadNotationRules termRec tokText rest ctx s
    | _ =>
      tryLeadNotationRules termRec tokText rest ctx s

/-- Try matching trailing `NotationRule`s whose items start with `.var _ :: .sym secondSym :: remItems`. -/
def tryTrailNotationRules (termRec : ParserFn) (tokText : Sym) :
    List NotationRule → IxParserContext → ParserState → Option ParserState
  | [], _, _ => none
  | rule :: rest, ctx, s =>
    match rule.items with
    | .var _ _ :: .sym secondSym :: remItems =>
      if Nat.ble ctx.prec rule.prec && secondSym == tokText then
        let iniSz := s.stackSize
        let iniPos := s.pos
        let iniBytes := s.remBytes
        let lhsStx := s.stxStack.back
        let s1 := (tokenFn ctx s).popSyntax
        match matchNotationItems termRec remItems [lhsStx] ctx s1 with
        | some (capturedArgs, s2) =>
          let s2 := s2.shrinkStack (iniSz - 1)
          let nodeArgs := Syntax.mkSimpleIdentF rule.ruleName :: capturedArgs
          let callNode := Syntax.mkNodeListF SyntaxKindF.macroCall nodeArgs
          some (s2.pushSyntax callNode)
        | none =>
          tryTrailNotationRules termRec tokText rest ctx (s.restore iniSz iniPos iniBytes)
      else
        tryTrailNotationRules termRec tokText rest ctx s
    | _ =>
      tryTrailNotationRules termRec tokText rest ctx s

/-- First-order helper loops for tactics (zero closures in `manyLoop`/`sepByLoop`). -/
def sameLineRcasesPatAtomFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let (t?, s) := peekToken ctx s
  match t? with
  | some tok =>
    if hasLeadingNewline tok then s.mkUnexpectedError (s% "newline after rintro pattern")
    else rcasesPatStep false 32 ctx s
  | none => s.mkUnexpectedError (s% "end of rintro pattern")

def manySameLineRcasesPatAtomLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := sameLineRcasesPatAtomFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manySameLineRcasesPatAtomLoop ctx s' fuel

def manySameLineRcasesPatAtomFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manySameLineRcasesPatAtomLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

def sameLineTermArgFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let (t?, s) := peekToken ctx s
  match t? with
  | some tok =>
    if hasLeadingNewline tok then s.mkUnexpectedError (s% "newline before tactic argument")
    else withPrecFn argPrec termRec ctx s
  | none => s.mkUnexpectedError (s% "end of tactic argument")

def manySameLineTermArgLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := sameLineTermArgFn termRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manySameLineTermArgLoop termRec ctx s' fuel

def manySameLineTermArgFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manySameLineTermArgLoop termRec ctx s 1099511627776).mkNode SyntaxKindF.nullKind iniSz

def tacticRwRuleFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let rSz := s.stackSize
  let s := optionalFn (orelseFn (symbolFn (s% "←")) (symbolFn (s% "<-"))) ctx s
  let s := withPrecFn 0 termRec ctx s
  s.mkNode SyntaxKindF.tacticRwRule rSz

def sepByRwRuleCommaLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let sepIniSz := s.stackSize
    let sepIniPos := s.pos
    let sepIniBytes := s.remBytes
    let sSep := symbolFn (s% ",") ctx s
    if sSep.hasError then
      if Nat.beq sSep.pos sepIniPos then sSep.restore sepIniSz sepIniPos sepIniBytes else sSep
    else
      let sAfterSep := sSep.shrinkStack sepIniSz
      let sElem := tacticRwRuleFn termRec ctx sAfterSep
      if sElem.hasError then sElem
      else sepByRwRuleCommaLoop termRec ctx sElem fuel

def sepBy1RwRuleCommaFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := tacticRwRuleFn termRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (sepByRwRuleCommaLoop termRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

def sepByRwRuleCommaFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s1 := tacticRwRuleFn termRec ctx s
  if s1.hasError then
    if Nat.beq s1.pos iniPos then (s1.restore iniSz iniPos iniBytes).mkNode SyntaxKindF.nullKind iniSz
    else s1.mkNode SyntaxKindF.nullKind iniSz
  else
    (sepByRwRuleCommaLoop termRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

def tacticFirstBranchFn (tacticRec : Bool → Bool → ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let st := symbolFn (s% "|") ctx s
  if st.hasError then st else
  tacticRec false false ctx st.popSyntax

def manyTacticFirstBranchLoop (tacticRec : Bool → Bool → ParserFn) (ctx : IxParserContext) (s : ParserState) :
    Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := tacticFirstBranchFn tacticRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyTacticFirstBranchLoop tacticRec ctx s' fuel

def many1TacticFirstBranchFn (tacticRec : Bool → Bool → ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := tacticFirstBranchFn tacticRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyTacticFirstBranchLoop tacticRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

def tacticAltFn (tacticRec : Bool → Bool → ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s := symbolFn (s% "|") ctx s
  if s.hasError then s else
  let s := identFn ctx s
  let s := manyBinderIdentFn ctx s
  let s := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s
  let s := tacticRec false false ctx s
  s.mkNode SyntaxKindF.tacticAlt iniSz

def manyTacticAltLoop (tacticRec : Bool → Bool → ParserFn) (ctx : IxParserContext) (s : ParserState) :
    Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := tacticAltFn tacticRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyTacticAltLoop tacticRec ctx s' fuel

def manyTacticAltFn (tacticRec : Bool → Bool → ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyTacticAltLoop tacticRec ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Helper 1 for `tacticSeqCoreStep`: rewriting/simplification/binding/case tactics. -/
def tacticCoreBinders (termRec : ParserFn) (tacticRec : Bool → Bool → ParserFn)
    (stopAtFocus : Bool) (kw : Sym) (iniSz : Nat) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  if Sym.beq (kw) (s% "rw") || Sym.beq (kw) (s% "rewrite") then
    let s := tokenFn ctx s
    let s := symbolFn (s% "[") ctx s
    let s := sepBy1RwRuleCommaFn termRec ctx s
    let s := symbolFn (s% "]") ctx s
    let s := optionalFn (seqFn (nonReservedSymbolFn (s% "at")) identFn) ctx s
    s.mkNode SyntaxKindF.tacticRw iniSz
  else if Sym.beq (kw) (s% "simp") then
    let s := tokenFn ctx s
    let s := optionalFn (nonReservedSymbolFn (s% "only")) ctx s
    let s := optionalFn (fun c st =>
      let st := symbolFn (s% "[") c st
      if st.hasError then st else
      let st := sepByRwRuleCommaFn termRec c st
      if st.hasError then st else
      symbolFn (s% "]") c st) ctx s
    let s := optionalFn (seqFn (nonReservedSymbolFn (s% "at")) identFn) ctx s
    s.mkNode SyntaxKindF.tacticSimp iniSz
  else if Sym.beq (kw) (s% "dsimp") then
    let s := tokenFn ctx s
    let s := optionalFn (nonReservedSymbolFn (s% "only")) ctx s
    let s := optionalFn (fun c st =>
      let st := symbolFn (s% "[") c st
      if st.hasError then st else
      let st := sepByRwRuleCommaFn termRec c st
      if st.hasError then st else
      symbolFn (s% "]") c st) ctx s
    let s := optionalFn (seqFn (nonReservedSymbolFn (s% "at")) identFn) ctx s
    s.mkNode SyntaxKindF.tacticDSimp iniSz
  else if Sym.beq (kw) (s% "have") then
    let s := tokenFn ctx s
    let (tNext?, s) := peekToken ctx s
    let s :=
      if tokIsAtom (tNext?) (s% ":") || tokIsAtom (tNext?) (s% ":=") then
        s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
      else
        binderIdentFn ctx s
    let s := optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx s
    let s := symbolFn (s% ":=") ctx s
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticHave iniSz
  else if Sym.beq (kw) (s% "let") then
    let s := tokenFn ctx s
    let (tNext?, s) := peekToken ctx s
    let s :=
      if tokIsAtom (tNext?) (s% ":") || tokIsAtom (tNext?) (s% ":=") then
        s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
      else
        binderIdentFn ctx s
    let s := optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx s
    let s := symbolFn (s% ":=") ctx s
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticLet iniSz
  else if Sym.beq (kw) (s% "suffices") then
    let s := tokenFn ctx s
    let namedSuff : ParserFn := fun c st =>
      (binderIdentFn c st).bindState fun st =>
        if st.hasError then st else
        symbolFn (s% ":") c st
    let anonSuff : ParserFn := fun c st =>
      let st := st.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
      let (t?, st) := peekToken c st
      if tokIsAtom (t?) (s% ":") then tokenFn c st
      else st.pushSyntax (Syntax.mkSimpleAtomF (s% ":"))
    let s := tryOrElseFn namedSuff anonSuff ctx s
    let s := withPrecFn 0 termRec ctx s
    if s.hasError then s else
    let (modeTok?, s) := peekToken ctx s
    let s :=
      if tokIsAtom (modeTok?) (s% "by") || tokIsWord (modeTok?) (s% "by") then
        let s := tokenFn ctx s
        tacticRec stopAtFocus true ctx s
      else if tokIsWord (modeTok?) (s% "from") || tokIsAtom (modeTok?) (s% "from") then
        let s := tokenFn ctx s
        withPrecFn 0 termRec ctx s
      else
        s.mkUnexpectedError (s% "expected 'by' or 'from' in 'suffices' tactic")
    s.mkNode SyntaxKindF.tacticSuffices iniSz
  else if Sym.beq (kw) (s% "specialize") then
    let s := tokenFn ctx s
    let s := identFn ctx s
    let s := manySameLineTermArgFn termRec ctx s
    s.mkNode SyntaxKindF.tacticSpecialize iniSz
  else if Sym.beq (kw) (s% "clear") then
    let s := tokenFn ctx s
    let s := many1SameLineIdentFn ctx s
    s.mkNode SyntaxKindF.tacticClear iniSz
  else if Sym.beq (kw) (s% "revert") then
    let s := tokenFn ctx s
    let s := many1SameLineIdentFn ctx s
    s.mkNode SyntaxKindF.tacticRevert iniSz
  else if Sym.beq (kw) (s% "generalize") then
    let s := tokenFn ctx s
    let namedGen : ParserFn := fun c st =>
      (identFn c st).bindState fun st =>
        if st.hasError then st else
        (symbolFn (s% ":") c st).bindState fun st =>
          if st.hasError then st else
          st.popSyntax
    let unnamedGen : ParserFn := fun _ st =>
      st.pushSyntax (Syntax.mkSimpleIdentF FName.anon)
    let s := tryOrElseFn namedGen unnamedGen ctx s
    let s := withPrecFn 51 termRec ctx s
    let s := symbolFn (s% "=") ctx s
    let s := identFn ctx s
    s.mkNode SyntaxKindF.tacticGeneralize iniSz
  else if Sym.beq (kw) (s% "subst") then
    let s := tokenFn ctx s
    let s := many1SameLineIdentFn ctx s
    s.mkNode SyntaxKindF.tacticSubst iniSz
  else if Sym.beq (kw) (s% "by_cases") then
    let s := tokenFn ctx s
    let namedByCases : ParserFn := fun c st =>
      (identFn c st).bindState fun st =>
        if st.hasError then st else
        (symbolFn (s% ":") c st).bindState fun st =>
          if st.hasError then st else
          let st := st.popSyntax
          withPrecFn 0 termRec c st
    let unnamedByCases : ParserFn := fun c st =>
      let st := st.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "h")))
      withPrecFn 0 termRec c st
    let s := tryOrElseFn namedByCases unnamedByCases ctx s
    s.mkNode SyntaxKindF.tacticByCases iniSz
  else if Sym.beq (kw) (s% "by_contra") || Sym.beq (kw) (s% "by_contradiction") then
    let s := tokenFn ctx s
    let (nextT?, s) := peekToken ctx s
    let s := match nextT? with
      | some tok =>
        if !hasLeadingNewline tok then
          if stxIsIdent (tok) || stxIsAtom (tok) (s% "_") then binderIdentFn ctx s
          else s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
        else
          s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
      | none =>
        s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
    s.mkNode SyntaxKindF.tacticByContra iniSz
  else if Sym.beq (kw) (s% "cases") then
    let s := tokenFn ctx s
    let s := withPrecFn argPrec termRec ctx s
    let s := optionalFn (seqFn (symbolFn (s% "with")) (manyTacticAltFn tacticRec)) ctx s
    s.mkNode SyntaxKindF.tacticCases iniSz
  else if Sym.beq (kw) (s% "induction") then
    let s := tokenFn ctx s
    let s := withPrecFn argPrec termRec ctx s
    let s := optionalFn (seqFn (symbolFn (s% "with")) (manyTacticAltFn tacticRec)) ctx s
    s.mkNode SyntaxKindF.tacticInduction iniSz
  else
    match tryLeadNotationRules termRec kw ctx.env.notations ctx s with
    | some sHit => sHit
    | none      => s.mkUnexpectedError (s% "expected tactic")

/-- Helper 2 for `tacticSeqCoreStep`: simple term-less and single-term tactics. -/
def tacticCoreSimple (termRec : ParserFn) (tacticRec : Bool → Bool → ParserFn)
    (stopAtFocus : Bool) (kw : Sym) (iniSz : Nat) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let sameLineTerm0 : ParserFn := fun c st =>
    let (t?, st) := peekToken c st
    match t? with
    | some tok =>
      if hasLeadingNewline tok then st.mkUnexpectedError (s% "newline before optional tactic term")
      else withPrecFn 0 termRec c st
    | none => st.mkUnexpectedError (s% "end of optional tactic term")
  if Sym.beq (kw) (s% "exact") then
    let s := tokenFn ctx s
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticExact iniSz
  else if Sym.beq (kw) (s% "apply") then
    let s := tokenFn ctx s
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticApply iniSz
  else if Sym.beq (kw) (s% "refine") then
    let s := tokenFn ctx s
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticRefine iniSz
  else if Sym.beq (kw) (s% "rfl") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticRfl iniSz
  else if Sym.beq (kw) (s% "decide") || Sym.beq (kw) (s% "native_decide") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticDecide iniSz
  else if Sym.beq (kw) (s% "norm_num") then
    let s := tokenFn ctx s
    let s := optionalFn (seqFn (nonReservedSymbolFn (s% "at")) identFn) ctx s
    s.mkNode SyntaxKindF.tacticNormNum iniSz
  else if Sym.beq (kw) (s% "ring") || Sym.beq (kw) (s% "ring_nf") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticRing iniSz
  else if Sym.beq (kw) (s% "omega") || Sym.beq (kw) (s% "linarith") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticOmega iniSz
  else if Sym.beq (kw) (s% "assumption") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticAssumption iniSz
  else if Sym.beq (kw) (s% "trivial") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticTrivial iniSz
  else if Sym.beq (kw) (s% "contradiction") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticContradiction iniSz
  else if Sym.beq (kw) (s% "exfalso") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticExfalso iniSz
  else if Sym.beq (kw) (s% "done") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticDone iniSz
  else if Sym.beq (kw) (s% "constructor") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticConstructor iniSz
  else if Sym.beq (kw) (s% "left") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticLeft iniSz
  else if Sym.beq (kw) (s% "right") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticRight iniSz
  else if Sym.beq (kw) (s% "split") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticSplit iniSz
  else if Sym.beq (kw) (s% "exists") || Sym.beq (kw) (s% "use") then
    let s := tokenFn ctx s
    let s := sepBy1TermCommaFn termRec false ctx s
    s.mkNode SyntaxKindF.tacticExists iniSz
  else if Sym.beq (kw) (s% "symm") || Sym.beq (kw) (s% "symmetry") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticSymm iniSz
  else if Sym.beq (kw) (s% "trans") || Sym.beq (kw) (s% "transitivity") then
    let s := tokenFn ctx s
    let s := optionalFn sameLineTerm0 ctx s
    s.mkNode SyntaxKindF.tacticTrans iniSz
  else if Sym.beq (kw) (s% "congr") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticCongr iniSz
  else if Sym.beq (kw) (s% "funext") then
    let s := tokenFn ctx s
    let s := manySameLineBinderIdentFn ctx s
    s.mkNode SyntaxKindF.tacticFunext iniSz
  else if Sym.beq (kw) (s% "ext") then
    let s := tokenFn ctx s
    let s := manySameLineBinderIdentFn ctx s
    s.mkNode SyntaxKindF.tacticExt iniSz
  else if Sym.beq (kw) (s% "sorry") || Sym.beq (kw) (s% "admit") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticSorry iniSz
  else if Sym.beq (kw) (s% "show") then
    let s := tokenFn ctx s
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticShow iniSz
  else if Sym.beq (kw) (s% "change") then
    let s := tokenFn ctx s
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticChange iniSz
  else
    tacticCoreBinders termRec tacticRec stopAtFocus kw iniSz ctx s

/-- Non-recursive single-step body of `tacticSeqCore`, split into small helpers for low circuit width. -/
def tacticSeqCoreStep (termRec : ParserFn) (tacticRec : Bool → Bool → ParserFn)
    (stopAtFocus : Bool) : ParserFn := fun ctx s =>
    let oneTactic : ParserFn := fun ctx s =>
      let (tok?, s) := peekToken ctx s
      let iniSz := s.stackSize
      match tok? with
      | some (.ident _ _ (.str .anon kw)) | some (.atom _ kw) =>
        if Sym.beq kw (s% "(") then
          let s := tokenFn ctx s
          let s := tacticRec false false ctx s
          let s := symbolFn (s% ")") ctx s
          s.mkNode SyntaxKindF.tacticParen iniSz
        else if Sym.beq kw (s% "·") || Sym.beq kw (s% ".") then
          let s := tokenFn ctx s
          let s := tacticRec true false ctx s
          s.mkNode SyntaxKindF.tacticFocus iniSz
        else if Sym.beq (kw) (s% "case") then
          let s := tokenFn ctx s
          let s := identFn ctx s
          let s := manySameLineBinderIdentFn ctx s
          let s := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s
          let s := tacticRec true false ctx s
          s.mkNode SyntaxKindF.tacticCase iniSz
        else if Sym.beq (kw) (s% "first") then
          let s := tokenFn ctx s
          let s := many1TacticFirstBranchFn tacticRec ctx s
          s.mkNode SyntaxKindF.tacticFirst iniSz
        else if Sym.beq (kw) (s% "try") then
          let s := tokenFn ctx s
          let s := tacticRec stopAtFocus true ctx s
          s.mkNode SyntaxKindF.tacticTry iniSz
        else if Sym.beq (kw) (s% "repeat") then
          let s := tokenFn ctx s
          let s := tacticRec stopAtFocus true ctx s
          s.mkNode SyntaxKindF.tacticRepeat iniSz
        else if Sym.beq (kw) (s% "all_goals") then
          let s := tokenFn ctx s
          let s := tacticRec stopAtFocus true ctx s
          s.mkNode SyntaxKindF.tacticAllGoals iniSz
        else if Sym.beq (kw) (s% "any_goals") then
          let s := tokenFn ctx s
          let s := tacticRec stopAtFocus true ctx s
          s.mkNode SyntaxKindF.tacticAnyGoals iniSz
        else if Sym.beq (kw) (s% "intro") || Sym.beq (kw) (s% "intros") then
          let s := tokenFn ctx s
          let s := manySameLineBinderIdentFn ctx s
          s.mkNode SyntaxKindF.tacticIntro iniSz
        else if Sym.beq (kw) (s% "rintro") || Sym.beq (kw) (s% "rintros") then
          let s := tokenFn ctx s
          let s := manySameLineRcasesPatAtomFn ctx s
          let s := optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx s
          s.mkNode SyntaxKindF.tacticRintro iniSz
        else if Sym.beq (kw) (s% "rcases") then
          let s := tokenFn ctx s
          let namedTarget : ParserFn := fun c st =>
            (identFn c st).bindState fun st =>
              if st.hasError then st else
              (symbolFn (s% ":") c st).bindState fun st =>
                if st.hasError then st else
                let st := st.popSyntax
                withPrecFn 0 termRec c st
          let unnamedTarget : ParserFn := fun c st =>
            let st := st.pushSyntax (Syntax.mkSimpleIdentF FName.anon)
            withPrecFn 0 termRec c st
          let s := tryOrElseFn namedTarget unnamedTarget ctx s
          let s := optionalFn (seqFn (symbolFn (s% "with")) (rcasesPatStep true 32)) ctx s
          s.mkNode SyntaxKindF.tacticRcases iniSz
        else if Sym.beq (kw) (s% "obtain") then
          let s := tokenFn ctx s
          let (tNext?, s) := peekToken ctx s
          let s :=
            if tokIsAtom (tNext?) (s% ":") || tokIsAtom (tNext?) (s% ":=") then
              s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.rcasesPatIdent [Syntax.mkSimpleIdentF (FName.simple (s% "this"))])
            else
              rcasesPatStep true 32 ctx s
          let s := optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx s
          let s := symbolFn (s% ":=") ctx s
          let s := withPrecFn 0 termRec ctx s
          s.mkNode SyntaxKindF.tacticObtain iniSz
        else if Sym.beq (kw) (s% "calc") then
          let s := tokenFn ctx s
          let s := calcStepsFn termRec ctx s
          s.mkNode SyntaxKindF.tacticCalc iniSz
        else
          tacticCoreSimple termRec tacticRec stopAtFocus kw iniSz ctx s
      | _ =>
        s.mkUnexpectedError (s% "expected tactic")
    let iniSz := s.stackSize
    let s := oneTactic ctx s
    if s.hasError then s else
    let (nextTok?, s) := peekToken ctx s
    if tokIsAtom (nextTok?) (s% "<;>") then
      let s := tokenFn ctx s
      let s := tacticRec stopAtFocus true ctx s
      s.mkNode SyntaxKindF.tacticAndThen iniSz
    else
s

def manyTacticStepLoop (termRec : ParserFn) (tacticRec : Bool → Bool → ParserFn)
    (stopAtFocus : Bool) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let st := optionalFn (symbolFn (s% ";")) ctx s
    let st := st.popSyntax
    let s' :=
      if stopAtFocus then
        let (t?, st) := peekToken ctx st
        if isFocusOrCaseToken t? then st.mkUnexpectedError (s% "end of focused tactic block")
        else tacticSeqCoreStep termRec tacticRec stopAtFocus ctx st
      else
        tacticSeqCoreStep termRec tacticRec stopAtFocus ctx st
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyTacticStepLoop termRec tacticRec stopAtFocus ctx s' fuel

def tacticSeqCoreBody (termRec : ParserFn) (tacticRec : Bool → Bool → ParserFn)
    (stopAtFocus : Bool) (singleStep : Bool) : ParserFn :=
  if singleStep then
    tacticSeqCoreStep termRec tacticRec stopAtFocus
  else
    fun ctx s =>
      let iniSz := s.stackSize
      let s := tacticSeqCoreStep termRec tacticRec stopAtFocus ctx s
      if s.hasError then s else
      let s := manyTacticStepLoop termRec tacticRec stopAtFocus ctx s parseFuel
      s.mkNode SyntaxKindF.tacticSeq iniSz

/-- Parse a tactic sequence or single combinator step, structurally recursive on `fuel : Nat`. -/
def tacticSeqCore (termRec : ParserFn) (stopAtFocus : Bool) (singleStep : Bool) : Nat → ParserFn
  | 0 => fun _ s => s.mkUnexpectedError (s% "parser fuel exhausted in tactic")
  | fuel + 1 =>
    tacticSeqCoreBody termRec (fun sf ss => tacticSeqCore termRec sf ss fuel) stopAtFocus singleStep

/-- Parse a tactic sequence, structurally recursive on `fuel : Nat`. -/
def tacticSeqStep (termRec : ParserFn) (fuel : Nat) : ParserFn :=
  tacticSeqCore termRec false false fuel

/-- Parse a `| pat1, pat2 => rhs` branch of a `match` expression. -/
def matchAltFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let s := symbolFn (s% "|") ctx s
  if s.hasError then s else
  let s := sepBy1TermCommaFn termRec false ctx s
  if s.hasError then s else
  let s := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s
  if s.hasError then s else
  let s := withPrecFn 0 termRec ctx s
  s.mkNode SyntaxKindF.matchAlt iniSz

/-- First-order zero-or-more `matchAltFn` loop. -/
def manyMatchAltLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := matchAltFn termRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyMatchAltLoop termRec ctx s' fuel

def many1MatchAltFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := matchAltFn termRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyMatchAltLoop termRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order comma-separated structure field assignment `field := val` loop. -/
def structFieldAssignFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let fSz := s.stackSize
  let s := identFn ctx s
  let s := symbolFn (s% ":=") ctx s
  let s := withPrecFn 0 termRec ctx s
  s.mkNode SyntaxKindF.structFieldAssign fSz

def sepByFieldAssignCommaLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let sepIniSz := s.stackSize
    let sepIniPos := s.pos
    let sepIniBytes := s.remBytes
    let sSep := symbolFn (s% ",") ctx s
    if sSep.hasError then
      if Nat.beq sSep.pos sepIniPos then sSep.restore sepIniSz sepIniPos sepIniBytes else sSep
    else
      let sAfterSep := sSep.shrinkStack sepIniSz
      let pIniSz := sAfterSep.stackSize
      let pIniPos := sAfterSep.pos
      let pIniBytes := sAfterSep.remBytes
      let sElem := structFieldAssignFn termRec ctx sAfterSep
      if sElem.hasError then
        if Nat.beq sElem.pos pIniPos then sElem.restore pIniSz pIniPos pIniBytes else sElem
      else
        sepByFieldAssignCommaLoop termRec ctx sElem fuel

def sepByFieldAssignCommaFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s1 := structFieldAssignFn termRec ctx s
  if s1.hasError then
    if Nat.beq s1.pos iniPos then (s1.restore iniSz iniPos iniBytes).mkNode SyntaxKindF.nullKind iniSz
    else s1.mkNode SyntaxKindF.nullKind iniSz
  else
    (sepByFieldAssignCommaLoop termRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Attach `bVPref` and `bTy` to untyped `explicitBinder` nodes in a `∀ a b c : T, body` binder list. -/
def attachTypeToBinders (bVPref bTy : Stx) : List Stx → List Stx
  | [] => []
  | b :: bs =>
    let b' := match b with
      | .node info k (.scons p0 (.scons p1 (.scons _ (.scons p3 .snil)))) =>
        if k == SyntaxKindF.explicitBinder && Syntax.isNone p3 then
          .node info SyntaxKindF.explicitBinder (Stx.ofList [p0, p1, bVPref, bTy])
        else b
      | _ => b
    b' :: attachTypeToBinders bVPref bTy bs

/-- Monomorphic helper: build `binOpTerm #[idStx, opTok, rhsStx]` for each id in `ids`. -/
def mapBoundConds (opTok rhsStx : Stx) : List Stx → List Stx
  | [] => []
  | idStx :: rest =>
    Syntax.mkNodeListF SyntaxKindF.binOpTerm [idStx, opTok, rhsStx] :: mapBoundConds opTok rhsStx rest

/-- Extract any parenthesized bounded binder conditions `(x > 0)` from `binders`,
    returning `(cleanedBinders, boundConds)`. -/
def extractBinderBounds : List Stx → List Stx × List Stx
  | [] => ([], [])
  | b :: bs =>
    let (bs', restConds) := extractBinderBounds bs
    match b with
    | .node info k (.scons bPref (.scons idsNode (.scons vPref (.scons (.node _ bk (.scons (.atom _ tagSym) (.scons opTok (.scons rhsStx .snil)))) .snil)))) =>
      if k == SyntaxKindF.explicitBinder && bk == SyntaxKindF.binOpTerm && Sym.beq tagSym (s% "_bound") then
        let bClean := .node info SyntaxKindF.explicitBinder (Stx.ofList [bPref, idsNode, vPref, Syntax.mkNullNodeF .snil])
        let newConds := mapBoundConds opTok rhsStx (Syntax.getArgs idsNode).toList
        (bClean :: bs', newConds ++ restConds)
      else
        (b :: bs', restConds)
    | _ => (b :: bs', restConds)

/-- Build relational bound conditions `id opTok boundRhs` for all untyped `explicitBinder`s in `binders`. -/
def mkUnparenBoundConds (opTok boundRhs : Stx) : List Stx → List Stx
  | [] => []
  | b :: bs =>
    let here := match b with
      | .node _ k (.scons _ (.scons idsNode (.scons _ (.scons tyNode .snil)))) =>
        if k == SyntaxKindF.explicitBinder && Syntax.isNone tyNode then
          mapBoundConds opTok boundRhs (Syntax.getArgs idsNode).toList
        else []
      | _ => []
    here ++ mkUnparenBoundConds opTok boundRhs bs

/-- Monomorphic helper: expand one binder node's id list into single-var binders. -/
def mapSingleBinders (info : FSourceInfo) (bPref vPref tyNode : Stx) : List Stx → List Stx
  | [] => []
  | idStx :: rest =>
    Syntax.mkNodeListF SyntaxKindF.explicitBinder [bPref, Syntax.mkNodeListF SyntaxKindF.nullKind [idStx], vPref, tyNode] info ::
      mapSingleBinders info bPref vPref tyNode rest

/-- Expand a single binder node (`explicitBinder`, etc.) into one single-variable binder per identifier. -/
def expandSingleBinders (bStx : Stx) : List Stx :=
  match bStx with
  | .node info k (.scons bPref (.scons idsNode (.scons vPref (.scons tyNode .snil)))) =>
    if k == SyntaxKindF.explicitBinder || k == SyntaxKindF.implicitBinder ||
       k == SyntaxKindF.strictImplicitBinder || k == SyntaxKindF.instBinder then
      mapSingleBinders info bPref vPref tyNode (Syntax.getArgs idsNode).toList
    else
      [bStx]
  | _ => [bStx]

def flattenSingleBinders : List Stx → List Stx
  | [] => []
  | b :: bs => expandSingleBinders b ++ flattenSingleBinders bs

def foldExistsBinders (body : Stx) : List Stx → Stx
  | [] => body
  | b :: bs =>
    let acc := foldExistsBinders body bs
    let lam := Syntax.mkNodeListF SyntaxKindF.funTerm
      [Syntax.mkSimpleAtomF (s% "fun"), Syntax.mkNodeListF SyntaxKindF.nullKind [b], Syntax.mkSimpleAtomF (s% "=>"), acc]
    Syntax.mkNodeListF SyntaxKindF.appTerm [Syntax.mkSimpleIdentF (FName.simple (s% "Exists")), lam]

/-- Desugar `∃ b₁ ... bₙ, body` into nested `Exists (fun b₁ => ... (Exists (fun bₙ => body)))`. -/
def mkExistsFromBinders (binders : List Stx) (body : Stx) : Stx :=
  foldExistsBinders body (flattenSingleBinders binders)

def foldAndConds (body : Stx) : List Stx → Stx
  | [] => body
  | c :: cs => Syntax.mkNodeListF SyntaxKindF.binOpTerm [c, Syntax.mkSimpleAtomF (s% "∧"), foldAndConds body cs]

def foldArrowConds (emptyVPref body : Stx) : List Stx → Stx
  | [] => body
  | c :: cs => Syntax.mkNodeListF SyntaxKindF.arrowTerm [c, Syntax.mkSimpleAtomF (s% "→"), emptyVPref, foldArrowConds emptyVPref body cs]

/-- Monomorphic helper: build explicit binder nodes from a list of parameter names. -/
def mapParamNamesToBinders (emptyPref emptyVPref : Stx) : List FName → List Stx
  | [] => []
  | nm :: rest =>
    Syntax.mkNodeListF SyntaxKindF.explicitBinder
      [emptyPref, Syntax.mkNodeListF SyntaxKindF.nullKind [Syntax.mkSimpleIdentF nm], emptyVPref, Syntax.mkNullNodeF .snil] ::
      mapParamNamesToBinders emptyPref emptyVPref rest

/-- First-order structurally recursive worker replacing every `.atom _ "·"` in a list of
    syntax nodes (stopping at `byTactic` blocks) with fresh `_cd.0`, `_cd.1`, ... identifiers. -/
def replaceCenterDotsList :
    Nat → List Stx → List Stx → List FName → Nat → List Stx × List FName × Nat
  | 0, rem, revStxs, revNames, idx => (revStxs.reverse ++ rem, revNames.reverse, idx)
  | _ + 1, [], revStxs, revNames, idx => (revStxs.reverse, revNames.reverse, idx)
  | fuel + 1, a :: as, revStxs, revNames, idx =>
    match a with
    | .atom info sym =>
      if Sym.beq sym (s% "·") then
        let paramName := FName.mkNat (FName.simple (s% "_cd")) idx
        let idStx := Syntax.mkIdentF info (s% "_cd") paramName
        replaceCenterDotsList fuel as (idStx :: revStxs) (paramName :: revNames) (idx + 1)
      else
        replaceCenterDotsList fuel as (a :: revStxs) revNames idx
    | .node info kind args =>
      if kind == SyntaxKindF.byTactic then
        replaceCenterDotsList fuel as (a :: revStxs) revNames idx
      else
        let (newArgs, paramNames, idx') := replaceCenterDotsList fuel args.toList [] [] idx
        let a' := if paramNames.isEmpty then a else .node info kind (Stx.ofList newArgs)
        replaceCenterDotsList fuel as (a' :: revStxs) (paramNames.reverse ++ revNames) idx'
    | _ => replaceCenterDotsList fuel as (a :: revStxs) revNames idx

/-- Replace every `.atom _ "·"` in `stx` (stopping at `byTactic` blocks) with fresh parameter
    identifiers `_cd_0`, `_cd_1`, ... and return `(rewrittenStx, paramNames, nextIdx)`. -/
def replaceCenterDots (fuel : Nat) (stx : Stx) (nextIdx : Nat) : Stx × List FName × Nat :=
  match replaceCenterDotsList fuel [stx] [] [] nextIdx with
  | ([stx'], paramNames, nextIdx') => (stx', paramNames, nextIdx')
  | (_, paramNames, nextIdx') => (stx, paramNames, nextIdx')

/-- If `stx` contains any centered-dot placeholders `·`, wrap it in `fun _cd.0 _cd.1 ... => stx'`. -/
def expandCenterDots (stx : Stx) : Stx :=
  let (body', paramNames, _) := replaceCenterDots 4096 stx 0
  if paramNames.isEmpty then
    stx
  else
    let emptyPref := Syntax.mkNodeF SyntaxKindF.binderPrefix .snil
    let emptyVPref := Syntax.mkNodeF SyntaxKindF.valuePrefix .snil
    let binderNodes := mapParamNamesToBinders emptyPref emptyVPref paramNames
    Syntax.mkNodeListF SyntaxKindF.funTerm
      [Syntax.mkSimpleAtomF (s% "fun"), Syntax.mkNullNode (Array.mk binderNodes),
        Syntax.mkSimpleAtomF (s% "=>"), body']

/-- Helper 1 for `leadTermFn`: syntax quotation and antiquotation (`$`, `` `( ``, `` ` ``). -/
def leadTermQuote (termRec : ParserFn) (tacticFuel : Nat) (sym : Sym)
    (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let parseSyntaxQuoteBody : ParserFn := fun c st =>
    let tryCatPrefix : ParserFn := fun c2 st2 =>
      (identFn c2 st2).bindState fun st2 =>
        if st2.hasError then st2 else
        (symbolFn (s% "|") c2 st2).bindState fun st2 =>
          if st2.hasError then st2 else
          st2.popSyntax
    let noCatPrefix : ParserFn := fun _ st2 =>
      st2.pushSyntax (Syntax.mkSimpleIdentF FName.anon)
    (tryOrElseFn tryCatPrefix noCatPrefix c st).bindState fun st =>
      let catId := Syntax.getIdF st.stxStack.back
      let st := st.popSyntax
      if catId == FName.simple (s% "tactic") then
        tryOrElseFn (tacticSeqCore termRec false true tacticFuel) (withPrecFn 0 termRec) c st
      else
        withPrecFn 0 termRec c st
  if Sym.beq (sym) (s% "$") then
    let iniSz := s.stackSize
    (symbolFn (s% "$") ctx s).bindState fun s =>
      bindPeek ctx s fun next? s =>
        if tokIsAtom (next?) (s% "(") then
          (symbolFn (s% "(") ctx s).bindState fun s =>
          (identFn ctx s).bindState fun s =>
          (symbolFn (s% ")") ctx s).bindState fun s =>
            if s.hasError then s else
            let idStx := s.stxStack.getD (iniSz + 2)
            let s := s.shrinkStack (iniSz + 1)
            (s.pushSyntax idStx).mkNode SyntaxKindF.antiquotTerm iniSz
        else
          (identFn ctx s).bindState fun s =>
            s.mkNode SyntaxKindF.antiquotTerm iniSz
  else if Sym.beq (sym) (s% "`(") then
    let iniSz := s.stackSize
    (symbolFn (s% "`(") ctx s).bindState fun s =>
    (parseSyntaxQuoteBody ctx s).bindState fun s =>
      if s.hasError then s else
      let inner := s.stxStack.back
      (symbolFn (s% ")") ctx s).bindState fun s =>
        if s.hasError then s else
        let s := s.shrinkStack iniSz
        s.pushSyntax inner
  else
    let iniSz := s.stackSize
    (symbolFn (s% "`") ctx s).bindState fun s =>
      bindPeek ctx s fun next? s =>
        if tokIsAtom (next?) (s% "(") then
          (symbolFn (s% "(") ctx s).bindState fun s =>
          (parseSyntaxQuoteBody ctx s).bindState fun s =>
            if s.hasError then s else
            let inner := s.stxStack.back
            (symbolFn (s% ")") ctx s).bindState fun s =>
              if s.hasError then s else
              let s := s.shrinkStack iniSz
              s.pushSyntax inner
        else
          (withPrecFn maxPrec termRec ctx s).bindState fun s =>
            if s.hasError then s else
            let inner := s.stxStack.back
            let s := s.shrinkStack iniSz
            s.pushSyntax inner

/-- Helper 2 for `leadTermFn`: quantifiers (`forall`, `∀`, `∃`). -/
def leadTermQuantifier (termRec : ParserFn) (isExists : Bool)
    (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (tokenFn ctx s).bindState fun s =>
  (many1SimpleOrBracketedBinderFn termRec ctx s).bindState fun s =>
    if s.hasError then s else
    let finishQuantifier (sFinal : ParserState) (extraConds : List Stx) : ParserState :=
      if sFinal.hasError then sFinal else
      match sFinal.stxStack.rev with
      | bodyStx :: vPref :: commaTok :: bindersNode :: kwTok :: restRev =>
        let (cleanBinders, parenConds) := extractBinderBounds (Syntax.getArgs bindersNode).toList
        let allConds := parenConds ++ extraConds
        let emptyVPref := Syntax.mkNodeF SyntaxKindF.valuePrefix .snil
        if isExists then
          let bodyWithConds := foldAndConds bodyStx allConds
          let exStx := mkExistsFromBinders cleanBinders bodyWithConds
          ⟨⟨exStx :: restRev, iniSz + 1⟩, sFinal.lhsPrec, sFinal.pos, sFinal.remBytes, sFinal.cache, sFinal.errorMsg⟩
        else
          let bodyWithConds := foldArrowConds emptyVPref bodyStx allConds
          let newBinders := Syntax.mkNullNode (Array.mk cleanBinders)
          let forallNode := Syntax.mkNodeListF SyntaxKindF.forallTerm
            [kwTok, newBinders, commaTok, vPref, bodyWithConds]
          ⟨⟨forallNode :: restRev, iniSz + 1⟩, sFinal.lhsPrec, sFinal.pos, sFinal.remBytes, sFinal.cache, sFinal.errorMsg⟩
      | _ => sFinal.mkNode SyntaxKindF.forallTerm iniSz
    bindPeek ctx s fun sepTok? s =>
      match sepTok? with
      | some (.atom _ relSym) =>
        if Sym.beq relSym (s% ":") then
          (symbolFn (s% ":") ctx s).bindState fun s =>
          (valuePrefixFn ctx s).bindState fun s =>
            if s.hasError then s else
            (withPrecFn 0 termRec ctx s).bindState fun s =>
              if s.hasError then s else
              bindPeek ctx s fun afterTyTok? s =>
                if tokIsAtom (afterTyTok?) (s% ",") then
                  let s := match s.stxStack.rev with
                    | bTy :: bVPref :: _ :: bindersNode :: kwTok :: restRev =>
                      let updatedList := attachTypeToBinders bVPref bTy (Syntax.getArgs bindersNode).toList
                      let newBinders := Syntax.mkNodeListF SyntaxKindF.nullKind updatedList
                      ⟨⟨newBinders :: kwTok :: restRev, iniSz + 2⟩, s.lhsPrec, s.pos, s.remBytes, s.cache, s.errorMsg⟩
                    | _ => s
                  (symbolFn (s% ",") ctx s).bindState fun s =>
                  (valuePrefixFn ctx s).bindState fun s =>
                    if s.hasError then s else
                    (withPrecFn 0 termRec ctx s).bindState fun s =>
                      finishQuantifier s []
                else
                  finishQuantifier s []
        else if isBinderRelOp relSym then
          (tokenFn ctx s).bindState fun s =>
            let opTok := s.stxStack.back
            let s := s.popSyntax
            (withPrecFn 0 termRec ctx s).bindState fun s =>
              if s.hasError then s else
              let boundRhs := s.stxStack.back
              let s := s.popSyntax
              let bindersNode := s.stxStack.back
              let extraConds := mkUnparenBoundConds opTok boundRhs (Syntax.getArgs bindersNode).toList
              (symbolFn (s% ",") ctx s).bindState fun s =>
              (valuePrefixFn ctx s).bindState fun s =>
                if s.hasError then s else
                (withPrecFn 0 termRec ctx s).bindState fun s =>
                  finishQuantifier s extraConds
        else
          (symbolFn (s% ",") ctx s).bindState fun s =>
          (valuePrefixFn ctx s).bindState fun s =>
            if s.hasError then s else
            (withPrecFn 0 termRec ctx s).bindState fun s =>
              finishQuantifier s []
      | _ =>
        (symbolFn (s% ",") ctx s).bindState fun s =>
        (valuePrefixFn ctx s).bindState fun s =>
          if s.hasError then s else
          (withPrecFn 0 termRec ctx s).bindState fun s =>
            finishQuantifier s []

/-- Helper 3 for `leadTermFn`: `let`, `let @[borrow]`, `let rec`, and `have`. -/
def leadTermLetHave (termRec : ParserFn) (isHave : Bool)
    (ctx : IxParserContext) (s : ParserState) : ParserState :=
  if !isHave then
    let iniSz := s.stackSize
    (symbolFn (s% "let") ctx s).bindState fun s =>
      bindPeek ctx s fun afterLet? s =>
        let isRec :=
          if tokIsWord (afterLet?) (s% "rec") || tokIsAtom (afterLet?) (s% "rec") then true
          else false
        let sSubKw :=
          if isRec then nonReservedSymbolFn (s% "rec") ctx s
          else s
        sSubKw.bindState fun s =>
        (letPrefixFn ctx s).bindState fun s =>
          if s.hasError then s else
          bindPeek ctx s fun patTok? s =>
            if tokIsAtom (patTok?) (s% "⟨") then
              let patSz := s.stackSize
              (symbolFn (s% "⟨") ctx s).bindState fun s =>
              (sepByTermCommaFn termRec true ctx s).bindState fun s =>
              (symbolFn (s% "⟩") ctx s).bindState fun s =>
              (s.mkNode SyntaxKindF.anonCtor patSz).bindState fun s =>
                if s.hasError then s else
                let anonPat := s.stxStack.back
                let s := s.popSyntax
                (optionalFn (fun c st =>
                  (symbolFn (s% ":") c st).bindState fun st =>
                    if st.hasError then st else
                    (valuePrefixFn c st).bindState fun st =>
                      withPrecFn 0 termRec c st) ctx s).bindState fun s =>
                  if s.hasError then s else
                  let optTyNode := s.stxStack.back
                  let s := s.popSyntax
                  (symbolFn (s% ":=") ctx s).bindState fun s =>
                  (withPrecFn 0 termRec ctx s).bindState fun s =>
                    if s.hasError then s else
                    let valStx := s.stxStack.back
                    let s := s.popSyntax
                    (optionalFn (orelseFn (symbolFn (s% ";")) (symbolFn (s% "in"))) ctx s).bindState fun s =>
                    (withPrecFn 0 termRec ctx s).bindState fun s =>
                      if s.hasError then s else
                      let bodyStx := s.stxStack.back
                      let s := s.shrinkStack iniSz
                      let discrStx :=
                        if Nat.ble 3 (Syntax.getNumArgs optTyNode) then
                          Syntax.mkNodeListF SyntaxKindF.typeAscription
                            [Syntax.mkSimpleAtomF (s% "("), valStx, Syntax.mkSimpleAtomF (s% ":"),
                              Syntax.getArg optTyNode 1, Syntax.getArg optTyNode 2, Syntax.mkSimpleAtomF (s% ")")]
                        else valStx
                      let altNode := Syntax.mkNodeListF SyntaxKindF.matchAlt
                        [Syntax.mkSimpleAtomF (s% "|"), Syntax.mkNodeListF SyntaxKindF.nullKind [anonPat],
                          Syntax.mkSimpleAtomF (s% "=>"), bodyStx]
                      let matchNode := Syntax.mkNodeListF SyntaxKindF.matchTerm
                        [Syntax.mkSimpleAtomF (s% "match"), Syntax.mkNodeListF SyntaxKindF.nullKind [discrStx],
                          Syntax.mkSimpleAtomF (s% "with"), Syntax.mkNodeListF SyntaxKindF.nullKind [altNode]]
                      s.pushSyntax matchNode
            else
              (binderIdentFn ctx s).bindState fun s =>
                if s.hasError then s else
                (manySimpleOrBracketedBinderFn termRec ctx s).bindState fun s =>
                (optionalFn (fun c st =>
                  (symbolFn (s% ":") c st).bindState fun st =>
                    if st.hasError then st else
                    (valuePrefixFn c st).bindState fun st =>
                      withPrecFn 0 termRec c st) ctx s).bindState fun s =>
                  if s.hasError then s else
                  bindPeek ctx s fun rhsTok? s =>
                    let sAfterRhs :=
                      if tokIsAtom (rhsTok?) (s% "|") then
                        if isRec then
                          let s := s.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))
                          many1MatchAltFn termRec ctx s
                        else
                          symbolFn (s% ":=") ctx s
                      else
                        (symbolFn (s% ":=") ctx s).bindState fun s =>
                          if s.hasError then s else withPrecFn 0 termRec ctx s
                    sAfterRhs.bindState fun s =>
                      if s.hasError then s else
                      (optionalFn (orelseFn (symbolFn (s% ";")) (symbolFn (s% "in"))) ctx s).bindState fun s =>
                      (withPrecFn 0 termRec ctx s).bindState fun s =>
                        let nodeKind :=
                          if isRec then SyntaxKindF.letRecTerm
                          else SyntaxKindF.letTerm
                        s.mkNode nodeKind iniSz
  else
    let iniSz := s.stackSize
    (symbolFn (s% "have") ctx s).bindState fun s =>
      bindPeek ctx s fun patTok? s =>
        if tokIsAtom (patTok?) (s% "⟨") then
          let patSz := s.stackSize
          (symbolFn (s% "⟨") ctx s).bindState fun s =>
          (sepByTermCommaFn termRec true ctx s).bindState fun s =>
          (symbolFn (s% "⟩") ctx s).bindState fun s =>
          (s.mkNode SyntaxKindF.anonCtor patSz).bindState fun s =>
            if s.hasError then s else
            let anonPat := s.stxStack.back
            let s := s.popSyntax
            (optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx s).bindState fun s =>
              if s.hasError then s else
              let optTyNode := s.stxStack.back
              let s := s.popSyntax
              (symbolFn (s% ":=") ctx s).bindState fun s =>
              (withPrecFn 0 termRec ctx s).bindState fun s =>
                if s.hasError then s else
                let valStx := s.stxStack.back
                let s := s.popSyntax
                (optionalFn (orelseFn (symbolFn (s% ";")) (symbolFn (s% "in"))) ctx s).bindState fun s =>
                (withPrecFn 0 termRec ctx s).bindState fun s =>
                  if s.hasError then s else
                  let bodyStx := s.stxStack.back
                  let s := s.shrinkStack iniSz
                  let discrStx :=
                    if Nat.ble 2 (Syntax.getNumArgs optTyNode) then
                      Syntax.mkNodeListF SyntaxKindF.typeAscription
                        [Syntax.mkSimpleAtomF (s% "("), valStx, Syntax.mkSimpleAtomF (s% ":"),
                          Syntax.mkNodeF SyntaxKindF.valuePrefix .snil,
                          Syntax.getArg optTyNode 1, Syntax.mkSimpleAtomF (s% ")")]
                    else valStx
                  let altNode := Syntax.mkNodeListF SyntaxKindF.matchAlt
                    [Syntax.mkSimpleAtomF (s% "|"), Syntax.mkNodeListF SyntaxKindF.nullKind [anonPat],
                      Syntax.mkSimpleAtomF (s% "=>"), bodyStx]
                  let matchNode := Syntax.mkNodeListF SyntaxKindF.matchTerm
                    [Syntax.mkSimpleAtomF (s% "match"), Syntax.mkNodeListF SyntaxKindF.nullKind [discrStx],
                      Syntax.mkSimpleAtomF (s% "with"), Syntax.mkNodeListF SyntaxKindF.nullKind [altNode]]
                  s.pushSyntax matchNode
        else
          let sAfterId :=
            if tokIsAtom (patTok?) (s% ":") || tokIsAtom (patTok?) (s% ":=") then
              s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
            else
              binderIdentFn ctx s
          sAfterId.bindState fun s =>
            if s.hasError then s else
            (optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx s).bindState fun s =>
              if s.hasError then s else
              (symbolFn (s% ":=") ctx s).bindState fun s =>
                if s.hasError then s else
                (withPrecFn 0 termRec ctx s).bindState fun s =>
                  if s.hasError then s else
                  (optionalFn (orelseFn (symbolFn (s% ";")) (symbolFn (s% "in"))) ctx s).bindState fun s =>
                  (withPrecFn 0 termRec ctx s).bindState fun s =>
                    s.mkNode SyntaxKindF.haveTerm iniSz

/-- Helper 4 for `leadTermFn`: delimited expressions (`(`, `{`, `⦃`, `{{`, `[`, `⟨`) and `if`/`match`/`by`/`calc`. -/
def leadTermDelims (termRec : ParserFn) (tacticFuel : Nat) (sym : Sym)
    (ctx : IxParserContext) (s : ParserState) : ParserState :=
  if Sym.beq (sym) (s% "if") then
    let iniSz := s.stackSize
    (symbolFn (s% "if") ctx s).bindState fun s =>
      let depCondAttempt : ParserFn := fun c st =>
        (binderIdentFn c st).bindState fun st =>
        (symbolFn (s% ":") c st).bindState fun st =>
          withPrecFn 0 termRec c st
      let plainCondAttempt : ParserFn := fun c st =>
        let st := st.pushSyntax (Syntax.mkNullNodeF .snil)
        withPrecFn 0 termRec c st
      (tryOrElseFn depCondAttempt plainCondAttempt ctx s).bindState fun s =>
      (symbolFn (s% "then") ctx s).bindState fun s =>
      (withPrecFn 0 termRec ctx s).bindState fun s =>
      (symbolFn (s% "else") ctx s).bindState fun s =>
      (withPrecFn 0 termRec ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.ifTerm iniSz
  else if Sym.beq (sym) (s% "match") then
    let iniSz := s.stackSize
    (symbolFn (s% "match") ctx s).bindState fun s =>
    (sepBy1TermCommaFn termRec false ctx s).bindState fun s =>
    (symbolFn (s% "with") ctx s).bindState fun s =>
    (many1MatchAltFn termRec ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.matchTerm iniSz
  else if Sym.beq (sym) (s% "by") then
    let iniSz := s.stackSize
    (symbolFn (s% "by") ctx s).bindState fun s =>
    (tacticSeqStep termRec tacticFuel ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.byTactic iniSz
  else if Sym.beq (sym) (s% "calc") then
    let iniSz := s.stackSize
    (symbolFn (s% "calc") ctx s).bindState fun s =>
      if s.hasError then s else
      let calcTok := s.stxStack.back
      (calcStepsFn termRec ctx s).bindState fun s =>
        if s.hasError then s else
        let stepsNode := s.stxStack.back
        let s := s.shrinkStack iniSz
        let tacNode := Syntax.mkNodeListF SyntaxKindF.tacticCalc [calcTok, stepsNode]
        s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.byTactic [calcTok, tacNode])
  else if Sym.beq (sym) (s% "(") then
    let depPiAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (many1BracketedBinderFn termRec c st).bindState fun st =>
        if st.hasError then st else
        (orelseFn (symbolFn (s% "→")) (symbolFn (s% "->")) c st).bindState fun st =>
          if st.hasError then st else
          (valuePrefixFn c st).bindState fun st =>
            if st.hasError then st else
            (withPrecFn (arrowPrec - 1) termRec c st).bindState fun st =>
              st.mkNode SyntaxKindF.forallTerm pSz
    let parenAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (symbolFn (s% "(") c st).bindState fun st =>
        if st.hasError then st else
        bindPeek c st fun next? st =>
          if tokIsAtom (next?) (s% ")") then
            (symbolFn (s% ")") c st).bindState fun st =>
              st.mkNode SyntaxKindF.tupleTerm pSz
          else
            (withPrecFn 0 termRec c st).bindState fun st =>
              if st.hasError then st else
              bindPeek c st fun afterFirst? st =>
                if tokIsAtom (afterFirst?) (s% ":") then
                  (symbolFn (s% ":") c st).bindState fun st =>
                  (valuePrefixFn c st).bindState fun st =>
                    if st.hasError then st else
                    (withPrecFn 0 termRec c st).bindState fun st =>
                    (symbolFn (s% ")") c st).bindState fun st =>
                      st.mkNode SyntaxKindF.typeAscription pSz
                else if tokIsAtom (afterFirst?) (s% ",") then
                  (symbolFn (s% ",") c st).bindState fun st =>
                  (sepBy1TermCommaFn termRec true c st).bindState fun st =>
                  (symbolFn (s% ")") c st).bindState fun st =>
                  (st.mkNode SyntaxKindF.tupleTerm pSz).bindState fun st =>
                    if st.hasError then st else
                    let tup := expandCenterDots st.stxStack.back
                    let st := st.shrinkStack pSz
                    st.pushSyntax tup
                else
                  let inner := expandCenterDots st.stxStack.back
                  (symbolFn (s% ")") c st).bindState fun st =>
                    if st.hasError then st else
                    let st := st.shrinkStack pSz
                    st.pushSyntax inner
    tryOrElseFn depPiAttempt parenAttempt ctx s
  else if Sym.beq (sym) (s% "{") || Sym.beq (sym) (s% "⦃") || Sym.beq (sym) (s% "{{") then
    let depPiAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (many1BracketedBinderFn termRec c st).bindState fun st =>
        if st.hasError then st else
        (orelseFn (symbolFn (s% "→")) (symbolFn (s% "->")) c st).bindState fun st =>
          if st.hasError then st else
          (valuePrefixFn c st).bindState fun st =>
            if st.hasError then st else
            (withPrecFn (arrowPrec - 1) termRec c st).bindState fun st =>
              st.mkNode SyntaxKindF.forallTerm pSz
    let structInstAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (symbolFn (s% "{") c st).bindState fun st =>
        if st.hasError then st else
        let withAttempt : ParserFn := fun c2 st2 =>
          (withPrecFn 0 termRec c2 st2).bindState fun st2 =>
            if st2.hasError then st2 else
            (symbolFn (s% "with") c2 st2).bindState fun st2 =>
              if st2.hasError then st2 else st2.popSyntax
        let noWith : ParserFn := fun _ st2 =>
          st2.pushSyntax (Syntax.mkNullNodeF .snil)
        (tryOrElseFn withAttempt noWith c st).bindState fun st =>
          (sepByFieldAssignCommaFn termRec c st).bindState fun st =>
          (symbolFn (s% "}") c st).bindState fun st =>
            st.mkNode SyntaxKindF.structInst pSz
    tryOrElseFn depPiAttempt structInstAttempt ctx s
  else if Sym.beq (sym) (s% "[") then
    let depPiAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (many1BracketedBinderFn termRec c st).bindState fun st =>
        if st.hasError then st else
        (orelseFn (symbolFn (s% "→")) (symbolFn (s% "->")) c st).bindState fun st =>
          if st.hasError then st else
          (valuePrefixFn c st).bindState fun st =>
            if st.hasError then st else
            (withPrecFn (arrowPrec - 1) termRec c st).bindState fun st =>
              st.mkNode SyntaxKindF.forallTerm pSz
    let listLitAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (symbolFn (s% "[") c st).bindState fun st =>
        if st.hasError then st else
        (sepByTermCommaFn termRec true c st).bindState fun st =>
        (symbolFn (s% "]") c st).bindState fun st =>
          st.mkNode SyntaxKindF.listLit pSz
    tryOrElseFn depPiAttempt listLitAttempt ctx s
  else if Sym.beq (sym) (s% "⟨") then
    let iniSz := s.stackSize
    (symbolFn (s% "⟨") ctx s).bindState fun s =>
    (sepByTermCommaFn termRec true ctx s).bindState fun s =>
    (symbolFn (s% "⟩") ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.anonCtor iniSz
  else if Sym.beq (sym) (s% "-") || Sym.beq (sym) (s% "!") || Sym.beq (sym) (s% "¬") then
    let iniSz := s.stackSize
    (tokenFn ctx s).bindState fun s =>
    (withPrecFn leadPrec termRec ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.unaryOpTerm iniSz
  else
    match findPrefixOp? ctx.env sym with
    | some op =>
      (tokenFn ctx s).bindState fun s =>
        let s := s.popSyntax
        (withPrecFn op.prec termRec ctx s).bindState fun s =>
          if s.hasError then s else
          match op.targetFn with
          | some fnName =>
            let argStx := s.stxStack.back
            let s := s.popSyntax
            s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm [Syntax.mkSimpleIdentF fnName, argStx])
          | none => s
    | none =>
      s.mkUnexpectedError (s% "unexpected token in term")

/-- Parse a leading expression, split into small modular helpers for low circuit width. -/
def leadTermFn (termRec : ParserFn) (tacticFuel : Nat) : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    let leadNotationHit? : Option ParserState :=
      match ctx.env.notations, tok? with
      | [], _ | _, none => none
      | nots, some tok =>
        let tStr := tokenText tok
        if tStr.isEmpty then none
        else tryLeadNotationRules termRec tStr nots ctx s
    match leadNotationHit? with
    | some sHit => sHit
    | none =>
      match tok? with
      | none => s.mkEOIError [(s% "term")]
      -- 1. Literals & content-hash references
      | some (.node _ k _) =>
        if k == SyntaxKindF.numLit || k == SyntaxKindF.strLit ||
           k == SyntaxKindF.charLit || k == SyntaxKindF.hashRef then
          tokenFn ctx s
        else
          s.mkUnexpectedError (s% "unexpected syntax node in term")
      -- 2. Identifiers (with optional `.{u, v}` universe levels)
      | some (.ident ..) =>
        let iniSz := s.stackSize
        (identFn ctx s).bindState fun s =>
          bindPeek ctx s fun nextTok? s =>
            if tokIsAtom (nextTok?) (s% ".{") then
              (optUnivArgsFn ctx s).bindState fun s =>
                s.mkNode SyntaxKindF.explicitTerm iniSz
            else s
      -- 3. Keywords and leading symbols (O(1) first-byte dispatch!)
      | some (.atom _ sym) =>
        match sym with
        | .nil => s.mkUnexpectedError (s% "unexpected token in term")
        | .cons b0 rest =>
          -- Fast path for delimiters & prefix ops (`(`, `{`, `[`, `if`, `match`, `by`, `calc`, `-`, `!`, `⟨`, `⦃`, `¬`)
          if Nat.beq b0 40 || Nat.beq b0 123 || Nat.beq b0 91 || Nat.beq b0 45 || Nat.beq b0 33 ||
             Nat.beq b0 105 || Nat.beq b0 109 || Nat.beq b0 98 || Nat.beq b0 99 then
            leadTermDelims termRec tacticFuel sym ctx s
          else if Nat.beq b0 84 && Sym.beq rest (s% "ype") then
            let iniSz := s.stackSize
            (symbolFn (s% "Type") ctx s).bindState fun s =>
              bindPeek ctx s fun nextTok? s =>
                let sAfterLvl := match nextTok? with
                  | some (.node _ k _) =>
                    if k == SyntaxKindF.numLit then levelFn ctx s
                    else s.pushSyntax (Syntax.mkNullNodeF .snil)
                  | some (.ident ..) =>
                    optionalFn (withPrecFn maxPrec (levelAtomFn levelFn)) ctx s
                  | some (.atom _ v) =>
                    if Sym.beq v (s% "(") then
                      optionalFn (withPrecFn maxPrec (levelAtomFn levelFn)) ctx s
                    else s.pushSyntax (Syntax.mkNullNodeF .snil)
                  | _ => s.pushSyntax (Syntax.mkNullNodeF .snil)
                sAfterLvl.bindState fun s =>
                  s.mkNode SyntaxKindF.typeTerm iniSz
          else if Nat.beq b0 80 && Sym.beq rest (s% "rop") then
            let iniSz := s.stackSize
            (symbolFn (s% "Prop") ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.propTerm iniSz
          else if Nat.beq b0 95 && Sym.isEmpty rest then
            let iniSz := s.stackSize
            (symbolFn (s% "_") ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.holeTerm iniSz
          else if Nat.beq b0 102 then
            if Sym.beq rest (s% "un") then
              let iniSz := s.stackSize
              (tokenFn ctx s).bindState fun s =>
              (many1SimpleOrBracketedBinderFn termRec ctx s).bindState fun s =>
              (orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s).bindState fun s =>
              (withPrecFn 0 termRec ctx s).bindState fun s =>
                s.mkNode SyntaxKindF.funTerm iniSz
            else if Sym.beq rest (s% "orall") then
              leadTermQuantifier termRec false ctx s
            else
              leadTermDelims termRec tacticFuel sym ctx s
          else if Nat.beq b0 108 && Sym.beq rest (s% "et") then
            leadTermLetHave termRec false ctx s
          else if Nat.beq b0 104 && Sym.beq rest (s% "ave") then
            leadTermLetHave termRec true ctx s
          else if Nat.beq b0 64 && Sym.isEmpty rest then
            let iniSz := s.stackSize
            (symbolFn (s% "@") ctx s).bindState fun s =>
            (identFn ctx s).bindState fun s =>
            (optUnivArgsFn ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.explicitTerm iniSz
          else if Nat.beq b0 83 && Sym.beq rest (s% "ort") then
            let iniSz := s.stackSize
            (symbolFn (s% "Sort") ctx s).bindState fun s =>
            (optionalFn (withPrecFn maxPrec (levelAtomFn levelFn)) ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.sortTerm iniSz
          else if Nat.beq b0 115 && Sym.beq rest (s% "orry") then
            let iniSz := s.stackSize
            (symbolFn (s% "sorry") ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.sorryTerm iniSz
          else if Nat.beq b0 36 || Nat.beq b0 96 then
            leadTermQuote termRec tacticFuel sym ctx s
          else if Nat.beq b0 194 && (match rest with | .cons b1 .nil => Nat.beq b1 183 | _ => false) then
            tokenFn ctx s
          else if Nat.beq b0 206 && (match rest with | .cons b1 .nil => Nat.beq b1 187 | _ => false) then
            let iniSz := s.stackSize
            (tokenFn ctx s).bindState fun s =>
            (many1SimpleOrBracketedBinderFn termRec ctx s).bindState fun s =>
            (orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s).bindState fun s =>
            (withPrecFn 0 termRec ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.funTerm iniSz
          else if Sym.beq sym (s% "∀") || Sym.beq sym (s% "∃") then
            leadTermQuantifier termRec (Sym.beq sym (s% "∃")) ctx s
          else
            leadTermDelims termRec tacticFuel sym ctx s
      | _ =>
        s.mkUnexpectedError (s% "expected term")

/-- Cold helper for `trailingTermLoop`: check dynamic custom trailing notations. -/
def trailNotationStep (termRec : ParserFn) (tok : Stx) (nots : List NotationRule)
    (ctx : IxParserContext) (s : ParserState) : Option ParserState :=
  let tStr := tokenText tok
  if tStr.isEmpty then none
  else tryTrailNotationRules termRec tStr nots ctx s

/-- Cold helper for `trailingTermLoop`: dispatch `.field` projection, `→`/`->` arrow,
    binary infix operators, and postfix operators on an `.atom _ sym` token.
    Returns `some s'` if an operator matched, or `none` to fall through to juxtaposition. -/
def trailAtomOpStep (termRec : ParserFn) (sym : Sym)
    (ctx : IxParserContext) (s : ParserState) : Option ParserState :=
  -- 1. Field or index projection `.field` / `.0` (tightest binding, `maxPrec`)
  if Sym.beq sym (s% ".") && Nat.ble (ctx.prec + 1) maxPrec then
    let iniSz := s.stackSize
    let s := symbolFn (s% ".") ctx s
    let s := orelseFn identFn numLitFn ctx s
    if s.hasError then some s
    else some (s.mkTrailingNode SyntaxKindF.projTerm iniSz maxPrec)
  -- 2. Non-dependent function arrow `A → @[unique] B` / `A -> @[borrowed] B` (precedence `arrowPrec := 25`, right-assoc)
  else if (Sym.beq sym (s% "→") || Sym.beq sym (s% "->")) && Nat.ble ctx.prec arrowPrec then
    let iniSz := s.stackSize
    let s := tokenFn ctx s
    let s := valuePrefixFn ctx s
    if s.hasError then some s else
    let s := withPrecFn arrowPrec termRec ctx s
    if s.hasError then some s
    else some (s.mkTrailingNode SyntaxKindF.arrowTerm iniSz arrowPrec)
  -- 3. Registered binary infix operator
  else
    match findInfixOp? ctx.env sym ctx.prec with
    | some op =>
      let iniSz := s.stackSize
      let s := tokenFn ctx s
      let rhsMinPrec := match op.fixity with
        | .infixl => op.prec + 1
        | .infixr => op.prec
        | _       => op.prec + 1
      let s := withPrecFn rhsMinPrec termRec ctx s
      if s.hasError then some s
      else
        let sNext :=
          if op.kind == SyntaxKindF.appTerm then
            match op.targetFn with
            | some fnName =>
              let rhsStx := s.stxStack.back
              let s1 := s.shrinkStack (iniSz - 1)
              let lhsStx := s.stxStack.getD (iniSz - 1)
              let app1 := Syntax.mkNodeListF SyntaxKindF.appTerm [Syntax.mkSimpleIdentF fnName, lhsStx]
              let app2 := Syntax.mkNodeListF SyntaxKindF.appTerm [app1, rhsStx]
              s1.pushSyntax app2
            | none => s.mkTrailingNode op.kind iniSz op.prec
          else
            s.mkTrailingNode op.kind iniSz op.prec
        some sNext
    | none =>
      match findPostfixOp? ctx.env sym ctx.prec with
      | some op =>
        let iniSz := s.stackSize
        let s := tokenFn ctx s
        let sNext := match op.targetFn with
          | some fnName =>
            let lhsStx := s.stxStack.getD (iniSz - 1)
            let s1 := s.shrinkStack (iniSz - 1)
            s1.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm [Syntax.mkSimpleIdentF fnName, lhsStx])
          | none => s
        some sNext
      | none => none

/-- Pratt trailing loop: handles `.field` / `.0` projections, function application `f a`,
    substructural function arrows `A → !B`, and binary infix / postfix operators.
    Written without closure-creating `bindState`/`bindPeek` so `IxCC` `FuelErase` erases `fuel`
    and keeps the hot loop chip narrow. -/
def trailingTermLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) :
    Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    if s.hasError then s else
    let (tok?, s) := peekToken ctx s
    match tok? with
    | none => s
    | some tok =>
      let trailNotationHit? : Option ParserState :=
        match ctx.env.notations with
        | [] => none
        | nots => trailNotationStep termRec tok nots ctx s
      match trailNotationHit? with
      | some sHit => trailingTermLoop termRec ctx sHit fuel
      | none =>
        match tok with
        | .atom _ sym =>
          match trailAtomOpStep termRec sym ctx s with
          | some sNext => trailingTermLoop termRec ctx sNext fuel
          | none =>
            -- 4. Juxtaposition application `f arg` when `ctx.prec < argPrec` (on the same line)
            if Nat.ble (ctx.prec + 1) argPrec && !hasLeadingNewline tok && canStartArg ctx.env tok then
              let iniSz := s.stackSize
              let s := withPrecFn argPrec termRec ctx s
              if s.hasError then s else
              let s := s.mkTrailingNode SyntaxKindF.appTerm iniSz argPrec
              trailingTermLoop termRec ctx s fuel
            else
              s
        | _ =>
          -- Non-atom token (`.ident` or literal `.node`): skip operator lookups and check juxtaposition directly
          if Nat.ble (ctx.prec + 1) argPrec && !hasLeadingNewline tok && canStartArg ctx.env tok then
            let iniSz := s.stackSize
            let s := withPrecFn argPrec termRec ctx s
            if s.hasError then s else
            let s := s.mkTrailingNode SyntaxKindF.appTerm iniSz argPrec
            trailingTermLoop termRec ctx s fuel
          else
            s

/-- Parse an expression at minimum precedence `ctx.prec`, structurally recursive on `fuel : Nat`. -/
def termStep : Nat → ParserFn
  | 0 => fun _ s => s.mkUnexpectedError (s% "parser fuel exhausted in term")
  | fuel + 1 => fun ctx s =>
    let termRec := termStep fuel
    let s := leadTermFn termRec fuel ctx s
    if s.hasError then s else
    trailingTermLoop termRec ctx s parseFuel

/-- Default expression parser combinator (`termStep parseFuel`, `FuelErase`-ready). -/
def termFn : ParserFn := termStep parseFuel

/-- Convenience entry point: parse a standalone expression string into `Stx`. -/
def parseTerm (input : String) (env : IxParserEnv := defaultParserEnv)
    (fuel : Nat := parseFuel) : Except String Stx :=
  let inputCtx := InputContext.mkInputContext input "<term>"
  let ctx : IxParserContext := { inputCtx, env, prec := 0 }
  let s := termStep fuel ctx (ParserState.init inputCtx.bytes)
  match s.errorMsg with
  | some err => .error (ParserError.toString inputCtx err)
  | none =>
    if !atEOI ctx s then
      let err : ParserError := { pos := s.pos, unexpected := s% "unexpected trailing tokens" }
      .error (ParserError.toString inputCtx err)
    else
      .ok s.stxStack.back

end Ix.Frontend.Parser

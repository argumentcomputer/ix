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
  [(s% "("), (s% ")"), (s% "{"), (s% "}"), (s% "["), (s% "]"), (s% "⦃"), (s% "⦄"), (s% "⟨"), (s% "⟩"),
   (s% ":="), (s% "::"), (s% ":"), (s% ";"), (s% ","), (s% "."), (s% ".."), (s% "..."), (s% "|"), (s% "@["), (s% "@&"), (s% "@"), (s% "_"),
   (s% "#["), (s% "#"), (s% "?"), (s% "//"), (s% "''"),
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
  let env1 := env.addToken op.symbol
  { env1 with operators := op :: env1.operators }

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
    else if Nat.ble 195 b then
      match scanUtf8LetterLike (.cons b bs) with
      | some (revU, restU, _) =>
        let (rem, partSym, _) := scanIdentRestBytes parseFuel restU 0 revU
        splitNotationLiteralAux fuel rem (partSym :: revToks)
      | none =>
        let (rem, symBs) := scanSymRunBytes bs (.cons b .nil)
        splitNotationLiteralAux fuel rem (symBs :: revToks)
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
  { envWithToks with notations := rule :: envWithToks.notations }

/-- Merge custom operators and notations from `imported` into `base`. -/
def IxParserEnv.merge (base imported : IxParserEnv) : IxParserEnv :=
  let env1 := imported.operators.foldr (fun op acc =>
    if acc.operators.any (fun o => o.symbol == op.symbol && o.fixity == op.fixity) then acc
    else acc.addOperator op) base
  imported.notations.foldr (fun rule acc =>
    if acc.notations.any (fun r => r.ruleName == rule.ruleName) then acc
    else acc.addNotation rule) env1

/-! ## Universe Level Parser (`levelFn`) -/

/-- Parse an atomic universe level: numeric literal (wrapped as `levelLit`), `_` wildcard,
    identifier, or `( level )`. -/
def levelAtomFn (levelRec : ParserFn) : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    match tok? with
    | some (.node info k (.scons numAtom .snil)) =>
      if k == SyntaxKindF.numLit then
        (tokenFn ctx s).bindState fun s =>
          let s := s.popSyntax
          s.pushSyntax (Syntax.mkNodeF SyntaxKindF.levelLit (.scons numAtom .snil) info)
      else
        s.mkUnexpectedError (s% "expected universe level")
    | some (.ident ..) =>
      tokenFn ctx s
    | some (.atom info sym) =>
      if Sym.beq sym (s% "_") then
        (tokenFn ctx s).bindState fun s =>
          let s := s.popSyntax
          s.pushSyntax (Syntax.mkIdentF info (s% "_") (FName.simple (s% "_")))
      else if Sym.beq sym (s% "(") then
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
  match findPrefixOpLoop sym env.operators with
  | some op => some op
  | none => lookupMathlibPrefixOp? sym

def findPostfixOpLoop (sym : Sym) (minPrec : Nat) : List OperatorSpec → Option OperatorSpec
  | [] => none
  | op :: rest =>
    if op.fixity == .postfixOp && Nat.ble minPrec op.prec && op.symbol == sym then some op
    else findPostfixOpLoop sym minPrec rest

def findPostfixOp? (env : IxParserEnv) (sym : Sym) (minPrec : Nat) : Option OperatorSpec :=
  match findPostfixOpLoop sym minPrec env.operators with
  | some op => some op
  | none => lookupMathlibPostfixOp? sym minPrec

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

/-- Core punctuation / expression-leading atoms that MUST NEVER be disabled by
    `isNonLeadingNotationSym` when a user `notation` happens to mention `[`, `]`, `(`, `)`, `_`, etc.! -/
def isCoreExprAtomProtected (sym : Sym) : Bool :=
  match sym with
  | .cons b0 rest =>
    if Sym.isEmpty rest then
      Nat.beq b0 40 || Nat.beq b0 91 || Nat.beq b0 123 || Nat.beq b0 95 ||
      Nat.beq b0 64 || Nat.beq b0 36 || Nat.beq b0 96 || Nat.beq b0 63 ||
      Nat.beq b0 35 || Nat.beq b0 33 || Nat.beq b0 46
    else
      Sym.beq sym (s% "⟨") || Sym.beq sym (s% "⦃") || Sym.beq sym (s% "·") ||
      Sym.beq sym (s% "fun") || Sym.beq sym (s% "λ") || Sym.beq sym (s% "Type") ||
      Sym.beq sym (s% "Sort") || Sym.beq sym (s% "Prop") || Sym.beq sym (s% "sorry") ||
      Sym.beq sym (s% "true") || Sym.beq sym (s% "false") || Sym.beq sym (s% "#[") ||
      Sym.beq sym (s% "`(") || Sym.beq sym (s% "..") || Sym.beq sym (s% "...") ||
      Sym.beq sym (s% "‖") || Sym.beq sym (s% "⁅") || Sym.beq sym (s% "⟪") ||
      Sym.beq sym (s% "⟦") || Sym.beq sym (s% "‹") || Sym.beq sym (s% "⌈") ||
      Sym.beq sym (s% "⌊")
  | .nil => false

/-- True if `sym` appears only as a non-leading delimiter in `env.notations` (so it cannot start an argument). -/
def isNonLeadingNotationSym (env : IxParserEnv) (sym : Sym) : Bool :=
  if isCoreExprAtomProtected sym then false
  else
    match env.notations with
    | [] => false
    | nots => hasNonLeadNotationSymLoop sym nots && !hasLeadNotationSymLoop sym nots

/-- True if `sym` is a relational operator allowed in a bounded quantifier binder
    (`∀ x > 0, ...`, `∀ x ∈ s, ...`, `∃ x ⊆ t, ...`). -/
def isBinderRelOp (sym : Sym) : Bool :=
  sym == (s% ">") || sym == (s% "<") || sym == (s% "≥") || sym == (s% ">=") ||
  sym == (s% "≤") || sym == (s% "<=") || sym == (s% "≠") || sym == (s% "!=") ||
  sym == (s% "∈") || sym == (s% "∉") || sym == (s% "⊆") || sym == (s% "⊂") ||
  sym == (s% "⊇") || sym == (s% "⊃") || sym == (s% "∣") || sym == (s% "∤") ||
  sym == (s% "≺") || sym == (s% "≼") || sym == (s% "≻") || sym == (s% "≽") ||
  sym == (s% "⊑") || sym == (s% "⊒") || sym == (s% "⊏") || sym == (s% "⊐")

/-- Peek whether the next two tokens are `{` followed by `{` (contextual `{{ ... }}` strict-implicit binder,
    avoiding the greedy `}}` lexer bug on `{S : Scheme.{u}}`!). -/
def peekTwoLBraces (ctx : IxParserContext) (s : ParserState) : Bool :=
  let (t1?, s1) := peekToken ctx s
  if tokIsAtom t1? (s% "{") then
    let s2 := tokenFn ctx s1
    if s2.hasError then false
    else
      let (t2?, _) := peekToken ctx s2
      tokIsAtom t2? (s% "{")
  else
    false

/-- Peek whether a `.` token is immediately followed (zero space) by an identifier or numeric literal
    (leading-dot `.ctor` / `.1` syntax). -/
def peekIsLeadingDotTerm (ctx : IxParserContext) (s : ParserState) : Bool :=
  let (t1?, s1) := peekToken ctx s
  if tokIsAtom t1? (s% ".") then
    let s2 := tokenFn ctx s1
    if s2.hasError then false
    else
      let (t2?, _) := peekToken ctx s2
      match t2? with
      | some tok2 =>
        hasNoSpaceBefore s2 tok2 &&
        (stxIsIdent tok2 || Syntax.isOfKindF tok2 SyntaxKindF.numLit)
      | none => false
  else
    false

/-- Check if a token can start a function argument in juxtaposition `f a`. -/
def canStartArg (env : IxParserEnv) : Stx → Bool
  | .ident _ _ (.str .anon w) =>
    if Sym.beq w (s% "from") || Sym.beq w (s% "using") || Sym.beq w (s% "at") ||
       Sym.beq w (s% "generalizing") || Sym.beq w (s% "termination_by") ||
       Sym.beq w (s% "decreasing_by") then false
    else !isNonLeadingNotationSym env w
  | .ident .. => true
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

/-- Skip optional default value `:= term` (or auto-param `:= by ...`) inside a bracketed binder,
    preserving the 4-child binder AST shape expected by `Elab` and `Scope`. -/
def skipOptBinderDefault (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun tok? s =>
    if tokIsAtom tok? (s% ":=") then
      let dSz := s.stackSize
      (symbolFn (s% ":=") ctx s).bindState fun s =>
        if s.hasError then s else
        (withPrecFn 0 termRec ctx s).bindState fun s =>
          if s.hasError then s else s.shrinkStack dSz
    else s

/-- Parse an explicit binder `(@[erased] x y : A [:= d])` or `(x : A)` or bounded `(x ∈ s)` or `(x)`. -/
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
                    (withPrecFn 0 termRec ctx s).bindState fun s =>
                      if s.hasError then s else skipOptBinderDefault termRec ctx s
                else if Sym.beq sym (s% ":=") then
                  -- Untyped optional parameter `(canonicalOnly := false)`
                  let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                  let s := s.pushSyntax (Syntax.mkNullNodeF .snil)
                  skipOptBinderDefault termRec ctx s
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

/-- Parse an implicit binder `{@[erased] α β : Type [:= d]}` or `{x ∈ s}` or `{α β}`. -/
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
            let sAfterTy := match tok? with
              | some (.atom _ sym) =>
                if Sym.beq sym (s% ":") then
                  (symbolFn (s% ":") ctx s).bindState fun s =>
                    let s := s.popSyntax
                    let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                    (withPrecFn 0 termRec ctx s).bindState fun s =>
                      if s.hasError then s else skipOptBinderDefault termRec ctx s
                else if Sym.beq sym (s% ":=") then
                  -- Untyped optional parameter `(canonicalOnly := false)`
                  let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                  let s := s.pushSyntax (Syntax.mkNullNodeF .snil)
                  skipOptBinderDefault termRec ctx s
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
              (symbolFn (s% "}") ctx s).bindState fun s =>
                if s.hasError then s else
                (s.popSyntax).mkNode SyntaxKindF.implicitBinder iniSz

/-- Parse a strict-implicit binder `⦃x : A⦄` or contextual `{{x : A}}` (consuming two single
    `{` and two single `}` tokens so nested `.{u}}` never greedily swallows braces!). -/
def strictImplicitBinderFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    bindPeek ctx s fun tok? s =>
      let isDoubleBrace := tokIsAtom tok? (s% "{")
      let sOpen :=
        if isDoubleBrace then
          (symbolFn (s% "{") ctx s).bindState fun s =>
            if s.hasError then s else
            let s := s.popSyntax
            (symbolFn (s% "{") ctx s).bindState fun s =>
              if s.hasError then s else s.popSyntax
        else
          (symbolFn (s% "⦃") ctx s).bindState fun s =>
            if s.hasError then s else s.popSyntax
      sOpen.bindState fun s =>
        if s.hasError then s else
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
                      (withPrecFn 0 termRec ctx s).bindState fun s =>
                        if s.hasError then s else skipOptBinderDefault termRec ctx s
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
                let sClose :=
                  if isDoubleBrace then
                    (symbolFn (s% "}") ctx s).bindState fun s =>
                      if s.hasError then s else
                      let s := s.popSyntax
                      (symbolFn (s% "}") ctx s).bindState fun s =>
                        if s.hasError then s else s.popSyntax
                  else
                    (symbolFn (s% "⦄") ctx s).bindState fun s =>
                      if s.hasError then s else s.popSyntax
                sClose.bindState fun s =>
                  if s.hasError then s else
                  s.mkNode SyntaxKindF.strictImplicitBinder iniSz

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
        (skipOptBinderDefault termRec ctx s).bindState fun s =>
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

/-- Parse any bracketed binder `(...)`, `{...}`, `⦃...⦄`, `{{...}}`, `[...]`. -/
def bracketedBinderFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% "(") then explicitBinderFn termRec ctx s
    else if tokIsAtom (tok?) (s% "⦃") || peekTwoLBraces ctx s then strictImplicitBinderFn termRec ctx s
    else if tokIsAtom (tok?) (s% "{") then implicitBinderFn termRec ctx s
    else if tokIsAtom (tok?) (s% "[") then instBinderFn termRec ctx s
    else
      s.mkUnexpectedError (s% "expected binder")

/-- Parse a `fun` / `forall` binder: either a bracketed binder or an unparenthesized identifier `x`. -/
def simpleOrBracketedBinderFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% "(") || tokIsAtom (tok?) (s% "{") || tokIsAtom (tok?) (s% "⦃") || tokIsAtom (tok?) (s% "[") then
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
  -- Optional `@` prefix on `rintro @⟨...⟩` (explicit binder pattern)
  let s := bindPeek ctx s fun t0? s =>
    if tokIsAtom t0? (s% "@") then (tokenFn ctx s).popSyntax else s
  bindPeek ctx s fun tok? st =>
    let iniSz := st.stackSize
    if tokIsAtom (tok?) (s% "_") || tokIsAtom (tok?) (s% "-") then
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
      -- Optional `: Type` inside `(pat : T)` in `rintro`/`rcases`/`obtain`
      let st :=
        bindPeek ctx st fun c? st =>
          if tokIsAtom c? (s% ":") then
            let cSz := st.stackSize
            let st1 := (tokenFn ctx st).popSyntax
            let rec skipTy : Nat → Nat → ParserState → ParserState
              | 0, _, sCur => sCur
              | k + 1, d, sCur =>
                bindPeek ctx sCur fun t? sCur =>
                  match t? with
                  | none => sCur
                  | some t =>
                    if Nat.beq d 0 && stxIsAtom t (s% ")") then sCur
                    else if stxIsAtom t (s% "(") || stxIsAtom t (s% "[") || stxIsAtom t (s% "{") ||
                            stxIsAtom t (s% "⟨") || stxIsAtom t (s% "⦃") then
                      skipTy k (Nat.add d 1) (tokenFn ctx sCur).popSyntax
                    else if stxIsAtom t (s% ")") || stxIsAtom t (s% "]") || stxIsAtom t (s% "}") ||
                            stxIsAtom t (s% "⟩") || stxIsAtom t (s% "⦄") then
                      skipTy k (Nat.sub d 1) (tokenFn ctx sCur).popSyntax
                    else skipTy k d (tokenFn ctx sCur).popSyntax
            (skipTy 128 0 st1).shrinkStack cSz
          else st
      let st := symbolFn (s% ")") ctx st
      if st.hasError then st else
      let st := st.shrinkStack iniSz
      let items := Syntax.getArgs itemsNode
      if items.size == 1 then st.pushSyntax (items.getD 0 .missing)
      else st.pushSyntax (Syntax.mkNodeListF SyntaxKindF.rcasesPatTuple [itemsNode])
    else if tokIsAtom (tok?) (s% "[") then
      -- List pattern `[p1, p2]` in `rcases`/`obtain`/`let ⟨[y], hxy⟩`
      let st := (symbolFn (s% "[") ctx st).popSyntax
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
      let st := symbolFn (s% "]") ctx st
      if st.hasError then st else
      (st.popSyntax).mkNode SyntaxKindF.rcasesPatTuple iniSz
    else if tokIsIdent (tok?) then
      let st := (identFn ctx st).mkNode SyntaxKindF.rcasesPatIdent iniSz
      -- Optional inline type annotation `V : X.Opens` inside `obtain ⟨V : X.Opens, hV, e⟩`!
      bindPeek ctx st fun c? st =>
        if tokIsAtom c? (s% ":") then
          let cSz := st.stackSize
          let st1 := (tokenFn ctx st).popSyntax
          let rec skipInlineTy : Nat → Nat → ParserState → ParserState
            | 0, _, sCur => sCur
            | k + 1, d, sCur =>
              bindPeek ctx sCur fun t? sCur =>
                match t? with
                | none => sCur
                | some t =>
                  if Nat.beq d 0 && (stxIsAtom t (s% ",") || stxIsAtom t (s% "⟩") || stxIsAtom t (s% ")") ||
                                     stxIsAtom t (s% "]") || stxIsAtom t (s% "|") || stxIsAtom t (s% ":=") ||
                                     hasLeadingNewline t) then sCur
                  else if stxIsAtom t (s% "(") || stxIsAtom t (s% "[") || stxIsAtom t (s% "{") ||
                          stxIsAtom t (s% "⟨") || stxIsAtom t (s% "⦃") then
                    skipInlineTy k (Nat.add d 1) (tokenFn ctx sCur).popSyntax
                  else if stxIsAtom t (s% ")") || stxIsAtom t (s% "]") || stxIsAtom t (s% "}") ||
                          stxIsAtom t (s% "⟩") || stxIsAtom t (s% "⦄") then
                    skipInlineTy k (Nat.sub d 1) (tokenFn ctx sCur).popSyntax
                  else skipInlineTy k d (tokenFn ctx sCur).popSyntax
          (skipInlineTy 128 0 st1).shrinkStack cSz
        else st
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
                    (withPrecFn 0 termRec c st).bindState fun st =>
                      if st.hasError then st else
                      st.mkNode SyntaxKindF.binOpTerm relSz
                | _ =>
                  st.mkUnexpectedError (s% "expected relation operator after '_' in calc step")
          else
            withPrecFn 0 termRec c st
        (parseRel ctx s).bindState fun s =>
          if s.hasError then s else
          -- Support Lean 4 `calc headExpr\n  _ = rhs := proof` (first step without `:=`!)
          bindPeek ctx s fun sep? s =>
            if isFirst && !tokIsAtom sep? (s% ":=") && tokIsAtom sep? (s% "_") then
              let s := s.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))
              let s := s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
              s.mkNode SyntaxKindF.calcStep iniSz
            else
              (symbolFn (s% ":=") ctx s).bindState fun s =>
                if s.hasError then s else
                (withPrecFn 0 termRec ctx s).bindState fun s =>
                  if s.hasError then s else
                  s.mkNode SyntaxKindF.calcStep iniSz

/-- First-order zero-or-more `calcStepFn termRec false` loop.
    Only attempts continuation steps starting with `_` (or atomic fallback) so a following
    tactic / `·` / command never gets mistaken for a malformed `calc` step! -/
def manyCalcStepLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let (nextT?, s) := peekToken ctx s
    if !tokIsAtom nextT? (s% "_") then s
    else
      let s' := calcStepFn termRec false ctx s
      if s'.hasError then
        s'.restore iniSz iniPos iniBytes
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
  bindPeek ctx s fun tok? s =>
    -- Support `*` (simp [*]), `-h` (erase simp lemma), `+h`, `↓h`, `↑h`, `← h`, `<- h`
    if tokIsAtom tok? (s% "*") then
      let s := s.pushSyntax (Syntax.mkNullNodeF .snil)
      let s := tokenFn ctx s
      s.mkNode SyntaxKindF.tacticRwRule rSz
    else if tokIsAtom tok? (s% "-") || tokIsAtom tok? (s% "+") ||
            tokIsAtom tok? (s% "↓") || tokIsAtom tok? (s% "↑") then
      let s := (tokenFn ctx s).popSyntax
      let s := optionalFn (orelseFn (symbolFn (s% "←")) (symbolFn (s% "<-"))) ctx s
      let s := withPrecFn 0 termRec ctx s
      s.mkNode SyntaxKindF.tacticRwRule rSz
    else
      let s := optionalFn (orelseFn (symbolFn (s% "←")) (symbolFn (s% "<-"))) ctx s
      let s := withPrecFn 0 termRec ctx s
      s.mkNode SyntaxKindF.tacticRwRule rSz

/-- Parse optional Lean 4.15+ `+flag` / `-flag` / `(config := ...)` tactic config modifiers. -/
def skipTacticConfigMods (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | some tok =>
        if hasLeadingNewline tok then s
        else if stxIsAtom tok (s% "+") || stxIsAtom tok (s% "-") then
          let iniSz := s.stackSize
          let iniPos := s.pos
          let iniBytes := s.remBytes
          let s1 := tokenFn ctx s
          let (nt?, s1) := peekToken ctx s1
          match nt? with
          | some ntok =>
            if hasNoSpaceBefore s1 ntok && stxIsIdent ntok then
              let s2 := (tokenFn ctx s1).shrinkStack iniSz
              skipTacticConfigMods termRec ctx s2 fuel
            else s1.restore iniSz iniPos iniBytes
          | none => s1.restore iniSz iniPos iniBytes
        else if stxIsAtom tok (s% "(") then
          let iniSz := s.stackSize
          let iniPos := s.pos
          let iniBytes := s.remBytes
          let s1 := tokenFn ctx s
          let s2 := identFn ctx s1
          if s2.hasError then s2.restore iniSz iniPos iniBytes
          else
            let s3 := symbolFn (s% ":=") ctx s2
            if s3.hasError then s3.restore iniSz iniPos iniBytes
            else
              let s4 := withPrecFn 0 termRec ctx s3
              if s4.hasError then s4.restore iniSz iniPos iniBytes
              else
                let s5 := symbolFn (s% ")") ctx s4
                if s5.hasError then s5.restore iniSz iniPos iniBytes
                else skipTacticConfigMods termRec ctx (s5.shrinkStack iniSz) fuel
        else s
      | none => s

/-- Parse a Lean 4 tactic `at ...` location clause: `at *`, `at ⊢`, `at h1 h2 [⊢]`.
    Preserves the existing 2-child `nullKind` shape `[atom "at", firstIdent]` when a single
    hypothesis `at h` is given, so `Elab/Tactic.lean` continues working identically! -/
def tacticLocationAtLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | some tok =>
        if hasLeadingNewline tok then s
        else if stxIsAtom tok (s% "⊢") || stxIsAtom tok (s% "|-") then
          (tokenFn ctx s).popSyntax
        else if stxIsIdent tok then
          let s1 := (tokenFn ctx s).popSyntax
          tacticLocationAtLoop ctx s1 fuel
        else s
      | none => s

def optTacticLocationFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  bindPeek ctx s fun tok? s =>
    match tok? with
    | some tok =>
      if !hasLeadingNewline tok && stxIsWord tok (s% "at") then
        let s := nonReservedSymbolFn (s% "at") ctx s
        bindPeek ctx s fun locTok? s =>
          if tokIsAtom locTok? (s% "*") || tokIsAtom locTok? (s% "⊢") then
            let s := (tokenFn ctx s).popSyntax
            let s := s.pushSyntax (Syntax.mkSimpleIdentF FName.anon)
            s.mkNode SyntaxKindF.nullKind iniSz
          else
            let s := identFn ctx s
            if s.hasError then s
            else
              let s := tacticLocationAtLoop ctx s 32
              s.mkNode SyntaxKindF.nullKind iniSz
      else
        s.mkNode SyntaxKindF.nullKind iniSz
    | none => s.mkNode SyntaxKindF.nullKind iniSz

/-- True if `kw` is a known Lean 4 / Mathlib tactic handled via structured generic tactic parsing
    (AFTER `tryLeadNotationRules`, and NEVER matching `sorry`/`admit`/`native_decide`!). -/
def isKnownMathlibTactic (kw : Sym) : Bool :=
  Sym.beq kw (s% "simpa") || Sym.beq kw (s% "simpa!") || Sym.beq kw (s% "simp_rw") ||
  Sym.beq kw (s% "simp_all") || Sym.beq kw (s% "simp_all!") || Sym.beq kw (s% "simp?") ||
  Sym.beq kw (s% "simp!") || Sym.beq kw (s% "dsimp?") || Sym.beq kw (s% "dsimp!") ||
  Sym.beq kw (s% "rwa") || Sym.beq kw (s% "erw") || Sym.beq kw (s% "grw") ||
  Sym.beq kw (s% "rw?") || Sym.beq kw (s% "rw_mod_cast") || Sym.beq kw (s% "simp_mod_cast") ||
  Sym.beq kw (s% "grind") || Sym.beq kw (s% "grind?") || Sym.beq kw (s% "aesop") ||
  Sym.beq kw (s% "aesop_cat") || Sym.beq kw (s% "gcongr") || Sym.beq kw (s% "fun_prop") ||
  Sym.beq kw (s% "positivity") || Sym.beq kw (s% "lia") || Sym.beq kw (s% "convert") ||
  Sym.beq kw (s% "convert!") || Sym.beq kw (s% "classical") || Sym.beq kw (s% "infer_instance") ||
  Sym.beq kw (s% "filter_upwards") || Sym.beq kw (s% "split_ifs") || Sym.beq kw (s% "push_neg") ||
  Sym.beq kw (s% "norm_cast") || Sym.beq kw (s% "push_cast") || Sym.beq kw (s% "exact_mod_cast") ||
  Sym.beq kw (s% "field_simp") || Sym.beq kw (s% "abel") || Sym.beq kw (s% "abel_nf") ||
  Sym.beq kw (s% "group") || Sym.beq kw (s% "cat_disch") || Sym.beq kw (s% "replace") ||
  Sym.beq kw (s% "set") || Sym.beq kw (s% "unfold") || Sym.beq kw (s% "choose") ||
  Sym.beq kw (s% "lift") || Sym.beq kw (s% "wlog") || Sym.beq kw (s% "apply_fun") ||
  Sym.beq kw (s% "tauto") || Sym.beq kw (s% "tauto!") || Sym.beq kw (s% "itauto") ||
  Sym.beq kw (s% "nlinarith") || Sym.beq kw (s% "linarith!") || Sym.beq kw (s% "polyrith") ||
  Sym.beq kw (s% "bv_decide") || Sym.beq kw (s% "ac_rfl") || Sym.beq kw (s% "measurability") ||
  Sym.beq kw (s% "continuity") || Sym.beq kw (s% "finiteness") || Sym.beq kw (s% "bound") ||
  Sym.beq kw (s% "peel") || Sym.beq kw (s% "mono") || Sym.beq kw (s% "nontriviality") ||
  Sym.beq kw (s% "subsingleton") || Sym.beq kw (s% "fin_cases") || Sym.beq kw (s% "interval_cases") ||
  Sym.beq kw (s% "rename_i") || Sym.beq kw (s% "expose_names") || Sym.beq kw (s% "swap") ||
  Sym.beq kw (s% "rotate_left") || Sym.beq kw (s% "rotate_right") || Sym.beq kw (s% "skip") ||
  Sym.beq kw (s% "refine'") || Sym.beq kw (s% "cases'") || Sym.beq kw (s% "induction'") ||
  Sym.beq kw (s% "haveI") || Sym.beq kw (s% "letI") || Sym.beq kw (s% "exactI") ||
  Sym.beq kw (s% "by_cases'") || Sym.beq kw (s% "by_contra!") || Sym.beq kw (s% "congr!") ||
  Sym.beq kw (s% "decide!") || Sym.beq kw (s% "focus") || Sym.beq kw (s% "fail_if_success") ||
  Sym.beq kw (s% "guard_target") || Sym.beq kw (s% "guard_hyp") || Sym.beq kw (s% "on_goal") ||
  Sym.beq kw (s% "pick_goal") || Sym.beq kw (s% "ring1") || Sym.beq kw (s% "solve_by_elim") ||
  Sym.beq kw (s% "injection") || Sym.beq kw (s% "injections") || Sym.beq kw (s% "nofun") ||
  Sym.beq kw (s% "nomatch") || Sym.beq kw (s% "absurd") || Sym.beq kw (s% "exacts") ||
  Sym.beq kw (s% "ext1") || Sym.beq kw (s% "zify") || Sym.beq kw (s% "qify") ||
  Sym.beq kw (s% "rify") || Sym.beq kw (s% "linear_combination") || Sym.beq kw (s% "module") ||
  Sym.beq kw (s% "noncomm_ring") || Sym.beq kw (s% "simp_arith") || Sym.beq kw (s% "simp_wf") ||
  Sym.beq kw (s% "decreasing_tactic") || Sym.beq kw (s% "decreasing_trivial") ||
  Sym.beq kw (s% "extract_lets") || Sym.beq kw (s% "clear_value") || Sym.beq kw (s% "subst_vars") ||
  Sym.beq kw (s% "triv") || Sym.beq kw (s% "reflexivity") || Sym.beq kw (s% "assumption'") ||
  Sym.beq kw (s% "refine_lift") || Sym.beq kw (s% "existsi") || Sym.beq kw (s% "congr_arg") ||
  Sym.beq kw (s% "congr_fun") || Sym.beq kw (s% "abel1") || Sym.beq kw (s% "cc") ||
  Sym.beq kw (s% "decide_cbv") || Sym.beq kw (s% "norm_num1") || Sym.beq kw (s% "norm_num!") ||
  Sym.beq kw (s% "push_fin") || Sym.beq kw (s% "omega!") || Sym.beq kw (s% "ring1!") ||
  Sym.beq kw (s% "gcongr?") || Sym.beq kw (s% "exact?") || Sym.beq kw (s% "apply?") ||
  Sym.beq kw (s% "try?") || Sym.beq kw (s% "ext?") || Sym.beq kw (s% "rcases?") ||
  Sym.beq kw (s% "rintro?") || Sym.beq kw (s% "norm_swap") || Sym.beq kw (s% "swap_var") ||
  Sym.beq kw (s% "beta_reduce") || Sym.beq kw (s% "eta_reduce") || Sym.beq kw (s% "whnf") ||
  Sym.beq kw (s% "delta") || Sym.beq kw (s% "dsimp_all") || Sym.beq kw (s% "aesop?") ||
  Sym.beq kw (s% "tauto_set") || Sym.beq kw (s% "fin_omega") || Sym.beq kw (s% "bv_omega") ||
  Sym.beq kw (s% "ring_nf!") || Sym.beq kw (s% "field_simp!") || Sym.beq kw (s% "norm_cast!") ||
  Sym.beq kw (s% "inhabit") || Sym.beq kw (s% "casesm") || Sym.beq kw (s% "rw!") ||
  Sym.beq kw (s% "nth_rw") || Sym.beq kw (s% "nth_rewrite") || Sym.beq kw (s% "introv") ||
  Sym.beq kw (s% "contrapose") || Sym.beq kw (s% "contrapose!") || Sym.beq kw (s% "convert_to") ||
  Sym.beq kw (s% "mod_cast") || Sym.beq kw (s% "assumption_mod_cast") || Sym.beq kw (s% "rename") ||
  Sym.beq kw (s% "revert_deps") || Sym.beq kw (s% "generalize_proofs") || Sym.beq kw (s% "clear!") ||
  Sym.beq kw (s% "borelize") || Sym.beq kw (s% "to_dual") || Sym.beq kw (s% "tfae_have") ||
  Sym.beq kw (s% "tfae_finish") || Sym.beq kw (s% "set!") || Sym.beq kw (s% "let_fun") ||
  Sym.beq kw (s% "rel") || Sym.beq kw (s% "work_on_goal") || Sym.beq kw (s% "success_if_fail") ||
  Sym.beq kw (s% "library_search") || Sym.beq kw (s% "hint") || Sym.beq kw (s% "trace") ||
  Sym.beq kw (s% "dec_trivial") || Sym.beq kw (s% "pomega") || Sym.beq kw (s% "push_cast!") ||
  Sym.beq kw (s% "push_neg!") || Sym.beq kw (s% "split_ifs!") || Sym.beq kw (s% "unfold_projs") ||
  Sym.beq kw (s% "rfl!") || Sym.beq kw (s% "dsimp!") || Sym.beq kw (s% "simp_intro") ||
  Sym.beq kw (s% "use!") || Sym.beq kw (s% "aesop!") || Sym.beq kw (s% "fun_prop?") ||
  Sym.beq kw (s% "positivity!") || Sym.beq kw (s% "gcongr!") || Sym.beq kw (s% "linarith?") ||
  Sym.beq kw (s% "nlinarith!") || Sym.beq kw (s% "omega?") || Sym.beq kw (s% "ring?") ||
  Sym.beq kw (s% "abel!") || Sym.beq kw (s% "group!") || Sym.beq kw (s% "field_simp?") ||
  Sym.beq kw (s% "lhs") || Sym.beq kw (s% "rhs") || Sym.beq kw (s% "arg") ||
  Sym.beq kw (s% "enter") || Sym.beq kw (s% "pattern") || Sym.beq kw (s% "equals") ||
  Sym.beq kw (s% "discharge") || Sym.beq kw (s% "tactic") || Sym.beq kw (s% "get_elem_tactic") ||
  Sym.beq kw (s% "congrm") || Sym.beq kw (s% "by_cases!") || Sym.beq kw (s% "simpa?") ||
  Sym.beq kw (s% "grind!") || Sym.beq kw (s% "iterate") || Sym.beq kw (s% "trivial_decide") ||
  Sym.beq kw (s% "ac_nf") || Sym.beq kw (s% "calc_step") || Sym.beq kw (s% "simp_guard") ||
  Sym.beq kw (s% "rw_search") || Sym.beq kw (s% "tauto?") || Sym.beq kw (s% "rwa!") ||
  Sym.beq kw (s% "apply_assumption") || Sym.beq kw (s% "constructor!") ||
  Sym.beq kw (s% "fun_cases") || Sym.beq kw (s% "wlog!") || Sym.beq kw (s% "subst_eqs") ||
  Sym.beq kw (s% "cases_type") || Sym.beq kw (s% "cases_type!") || Sym.beq kw (s% "split_ands")

/-- True if `tok` terminates a generic Mathlib tactic argument list. -/
def isTacticArgStop (tok : Stx) : Bool :=
  stxIsAtom tok (s% ";") || stxIsAtom tok (s% "<;>") ||
  stxIsAtom tok (s% ")") || stxIsAtom tok (s% "]") || stxIsAtom tok (s% "}") ||
  stxIsAtom tok (s% "⟩") || stxIsAtom tok (s% "⦄") || stxIsAtom tok (s% "|") ||
  stxIsAtom tok (s% "·") || stxIsAtom tok (s% "where") || stxIsAtom tok (s% "end") ||
  stxIsAtom tok (s% "else") || stxIsAtom tok (s% "then") || stxIsAtom tok (s% ",")

/-- Consume balanced tokens for a known Mathlib tactic's arguments (respecting nested
    `(...)`, `[...]`, `{...}`, `⟨...⟩`, `⦃...⦄` across newlines inside brackets, AND consuming
    indented continuation lines strictly more indented than `tacCol`, e.g. `simpa [...] using!\n  (...)`!). -/
def consumeBalancedTacticArgsLoop (tacCol : Nat) (ctx : IxParserContext) (s : ParserState)
    (depth : Nat) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s
      | some tok =>
        if Nat.beq depth 0 then
          if isTacticArgStop tok then s
          else if hasLeadingNewline tok && !Nat.blt tacCol (peekedTokCol s) then s
          else if stxIsAtom tok (s% "(") || stxIsAtom tok (s% "[") || stxIsAtom tok (s% "{") ||
                  stxIsAtom tok (s% "⟨") || stxIsAtom tok (s% "⦃") || stxIsAtom tok (s% "#[") then
            let s1 := (tokenFn ctx s).popSyntax
            consumeBalancedTacticArgsLoop tacCol ctx s1 1 fuel
          else
            let s1 := (tokenFn ctx s).popSyntax
            consumeBalancedTacticArgsLoop tacCol ctx s1 0 fuel
        else
          if stxIsAtom tok (s% "(") || stxIsAtom tok (s% "[") || stxIsAtom tok (s% "{") ||
             stxIsAtom tok (s% "⟨") || stxIsAtom tok (s% "⦃") || stxIsAtom tok (s% "#[") then
            let s1 := (tokenFn ctx s).popSyntax
            consumeBalancedTacticArgsLoop tacCol ctx s1 (Nat.add depth 1) fuel
          else if stxIsAtom tok (s% ")") || stxIsAtom tok (s% "]") || stxIsAtom tok (s% "}") ||
                  stxIsAtom tok (s% "⟩") || stxIsAtom tok (s% "⦄") then
            let s1 := (tokenFn ctx s).popSyntax
            consumeBalancedTacticArgsLoop tacCol ctx s1 (Nat.sub depth 1) fuel
          else
            let s1 := (tokenFn ctx s).popSyntax
            consumeBalancedTacticArgsLoop tacCol ctx s1 depth fuel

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
  -- Optional `@` before constructor name (`| @le_succ_of_le k _ ih =>`)
  let s := bindPeek ctx s fun at? s =>
    if tokIsAtom at? (s% "@") then (tokenFn ctx s).popSyntax else s
  -- Accept `| ctor pats => ...`, `| .ctor pats => ...`, or `| _ => ...`
  let s := bindPeek ctx s fun t? s =>
    if tokIsAtom t? (s% "_") then
      (tokenFn ctx s).bindState fun s =>
        let s := s.popSyntax
        s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "_")))
    else if tokIsAtom t? (s% ".") then
      (tokenFn ctx s).bindState fun s =>
        identFn ctx s.popSyntax
    else
      identFn ctx s
  let s := manySameLineBinderIdentFn ctx s
  -- Support both `| ctor pats => tacSeq` AND bare `| ctor pats` (renaming-only `induction ... with | _ f n`!)
  bindPeek ctx s fun arr? s =>
    if tokIsAtom arr? (s% "=>") || tokIsAtom arr? (s% "↦") then
      let s := tokenFn ctx s
      let s := tacticRec false false ctx s
      s.mkNode SyntaxKindF.tacticAlt iniSz
    else
      let s := s.pushSyntax (Syntax.mkSimpleAtomF (s% "=>"))
      let s := s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.tacticSeq [])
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
    let s := skipTacticConfigMods termRec ctx s 8
    let s := symbolFn (s% "[") ctx s
    let s := sepBy1RwRuleCommaFn termRec ctx s
    let s := symbolFn (s% "]") ctx s
    let s := optTacticLocationFn ctx s
    s.mkNode SyntaxKindF.tacticRw iniSz
  else if Sym.beq (kw) (s% "simp") then
    let s := tokenFn ctx s
    let s := skipTacticConfigMods termRec ctx s 8
    let s := optionalFn (nonReservedSymbolFn (s% "only")) ctx s
    let s := optionalFn (fun c st =>
      let st := symbolFn (s% "[") c st
      if st.hasError then st else
      let st := sepByRwRuleCommaFn termRec c st
      if st.hasError then st else
      symbolFn (s% "]") c st) ctx s
    let s := optTacticLocationFn ctx s
    s.mkNode SyntaxKindF.tacticSimp iniSz
  else if Sym.beq (kw) (s% "dsimp") then
    let s := tokenFn ctx s
    let s := skipTacticConfigMods termRec ctx s 8
    let s := optionalFn (nonReservedSymbolFn (s% "only")) ctx s
    let s := optionalFn (fun c st =>
      let st := symbolFn (s% "[") c st
      if st.hasError then st else
      let st := sepByRwRuleCommaFn termRec c st
      if st.hasError then st else
      symbolFn (s% "]") c st) ctx s
    let s := optTacticLocationFn ctx s
    s.mkNode SyntaxKindF.tacticDSimp iniSz
  else if Sym.beq (kw) (s% "have") then
    let s := tokenFn ctx s
    let (tNext?, s) := peekToken ctx s
    if tokIsAtom tNext? (s% "⟨") then
      let s := rcasesPatStep true 32 ctx s
      let s := optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx s
      let s := symbolFn (s% ":=") ctx s
      let s := withPrecFn 0 termRec ctx s
      s.mkNode SyntaxKindF.tacticObtain iniSz
    else
      let s :=
        if tokIsAtom (tNext?) (s% ":") || tokIsAtom (tNext?) (s% ":=") then
          s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
        else
          binderIdentFn ctx s
      -- Skip optional binders on `have h (x : T) : P := ...` AND bare binders `have h b : P := ...`
      let s :=
        let bSz := s.stackSize
        let sB := manySimpleOrBracketedBinderFn termRec ctx s
        if sB.hasError then s else sB.shrinkStack bSz
      let s := optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx s
      let s := symbolFn (s% ":=") ctx s
      let s := withPrecFn 0 termRec ctx s
      s.mkNode SyntaxKindF.tacticHave iniSz
  else if Sym.beq (kw) (s% "let") then
    let s := tokenFn ctx s
    let (tNext?, s) := peekToken ctx s
    if tokIsAtom tNext? (s% "⟨") then
      let s := rcasesPatStep true 32 ctx s
      let s := optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx s
      let s := symbolFn (s% ":=") ctx s
      let s := withPrecFn 0 termRec ctx s
      s.mkNode SyntaxKindF.tacticObtain iniSz
    else
      let s :=
        if tokIsAtom (tNext?) (s% ":") || tokIsAtom (tNext?) (s% ":=") then
          s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
        else
          binderIdentFn ctx s
      let s :=
        let bSz := s.stackSize
        let sB := manyBracketedBinderFn termRec ctx s
        if sB.hasError then s else sB.shrinkStack bSz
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
    -- Optional `h :` or `_ :` before discriminant (`cases _ : compare b a`)
    let s :=
      let hSz := s.stackSize
      let hPos := s.pos
      let hBytes := s.remBytes
      let s1 := binderIdentFn ctx s
      if s1.hasError then s1.restore hSz hPos hBytes
      else
        let s2 := symbolFn (s% ":") ctx s1
        if s2.hasError then s2.restore hSz hPos hBytes else s2.shrinkStack hSz
    let s := withPrecFn 0 termRec ctx s
    -- Optional `using rec`
    let s :=
      bindPeek ctx s fun u? s =>
        if tokIsWord u? (s% "using") then
          let uSz := s.stackSize
          let s1 := tokenFn ctx s
          let s2 := withPrecFn argPrec termRec ctx s1
          if s2.hasError then s2 else s2.shrinkStack uSz
        else s
    let s := optionalFn (seqFn (symbolFn (s% "with")) (manyTacticAltFn tacticRec)) ctx s
    s.mkNode SyntaxKindF.tacticCases iniSz
  else if Sym.beq (kw) (s% "induction") then
    let s := tokenFn ctx s
    let s := withPrecFn 0 termRec ctx s
    -- Optional `using rec` and/or `generalizing x y`
    let s :=
      bindPeek ctx s fun u? s =>
        if tokIsWord u? (s% "using") then
          let uSz := s.stackSize
          let s1 := tokenFn ctx s
          let s2 := withPrecFn argPrec termRec ctx s1
          if s2.hasError then s2 else s2.shrinkStack uSz
        else s
    let s :=
      bindPeek ctx s fun g? s =>
        if tokIsWord g? (s% "generalizing") then
          let gSz := s.stackSize
          let s1 := tokenFn ctx s
          let s2 := many1SameLineIdentFn ctx s1
          if s2.hasError then s1.shrinkStack gSz else s2.shrinkStack gSz
        else s
    let s := optionalFn (seqFn (symbolFn (s% "with")) (manyTacticAltFn tacticRec)) ctx s
    s.mkNode SyntaxKindF.tacticInduction iniSz
  else if Sym.beq (kw) (s% "match") then
    -- Lean 4 `match` tactic: `match [(generalizing := ...)] [h :] discrs with | pat => tacSeq ...`
    let s := tokenFn ctx s
    let s := skipTacticConfigMods termRec ctx s 4
    let rec parseTacDiscrs : Nat → ParserState → ParserState
      | 0, st => st
      | k + 1, st =>
        let dSz := st.stackSize
        let dPos := st.pos
        let dBytes := st.remBytes
        let st1 :=
          let sId := identFn ctx st
          if sId.hasError then sId.restore dSz dPos dBytes
          else
            let sCol := symbolFn (s% ":") ctx sId
            if sCol.hasError then sCol.restore dSz dPos dBytes else sCol.shrinkStack dSz
        let st2 := withPrecFn 0 termRec ctx st1
        if st2.hasError then st2 else
        bindPeek ctx st2 fun c? st2 =>
          if tokIsAtom c? (s% ",") then parseTacDiscrs k (tokenFn ctx st2).popSyntax
          else st2
    let s := parseTacDiscrs 16 s
    if s.hasError then s else
    let s := symbolFn (s% "with") ctx s
    if s.hasError then s else
    let rec matchTacAltsLoop : Nat → ParserState → ParserState
      | 0, st => st
      | k + 1, st =>
        bindPeek ctx st fun b? st =>
          if tokIsAtom b? (s% "|") then
            let st := (symbolFn (s% "|") ctx st).popSyntax
            let st := sepBy1TermCommaFn termRec false ctx st
            if st.hasError then st else
            let st :=
              let rec skipOrPats : Nat → ParserState → ParserState
                | 0, sCur => sCur
                | m + 1, sCur =>
                  bindPeek ctx sCur fun p? sCur =>
                    if tokIsAtom p? (s% "|") then
                      let s1 := (tokenFn ctx sCur).popSyntax
                      let s2 := sepBy1TermCommaFn termRec false ctx s1
                      if s2.hasError then s2 else skipOrPats m s2
                    else sCur
              skipOrPats 32 st
            if st.hasError then st else
            let st := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx st
            if st.hasError then st else
            let st := tacticRec false false ctx st
            if st.hasError then st else matchTacAltsLoop k st
          else st
    let s := matchTacAltsLoop 64 s
    if s.hasError then s else
    (s.shrinkStack iniSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.macroCall [Syntax.mkSimpleAtomF (s% "match")])
  else if Sym.beq (kw) (s% "conv") || Sym.beq (kw) (s% "conv_lhs") || Sym.beq (kw) (s% "conv_rhs") then
    -- Lean 4 `conv [at h] [in pat] => tacSeq`, `conv_lhs [at h] => tacSeq`, `conv_rhs [at h] => tacSeq`
    let s := tokenFn ctx s
    let rec skipConvHdr : Nat → ParserState → ParserState
      | 0, st => st
      | k + 1, st =>
        bindPeek ctx st fun t? st =>
          match t? with
          | none => st
          | some t =>
            if stxIsAtom t (s% "=>") || stxIsAtom t (s% "↦") then st
            else skipConvHdr k (tokenFn ctx st).popSyntax
    let s := skipConvHdr 64 s
    let s := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s
    if s.hasError then s else
    let s := tacticRec stopAtFocus false ctx s
    if s.hasError then s else
    (s.shrinkStack iniSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.macroCall [Syntax.mkSimpleAtomF kw])
  else if Sym.beq (kw) (s% "open") || Sym.beq (kw) (s% "set_option") then
    -- Tactic-level `open ... in tacSeq` / `set_option ... in tacSeq` (ONLY when indented & `in` appears
    -- before any col-0 command, so top-level `open Lean` / `set_option ... in` after `by` is NEVER eaten!)
    let (preTok?, s) := peekToken ctx s
    let isCol0 := match preTok? with
      | some pt => hasLeadingNewline pt && Nat.beq (peekedTokCol s) 0
      | none => true
    if isCol0 then s.mkUnexpectedError (s% "expected tactic")
    else
      let oSz := s.stackSize
      let oPos := s.pos
      let oBytes := s.remBytes
      let s1 := (tokenFn ctx s).popSyntax
      let rec skipToIn : Nat → ParserState → Option ParserState
        | 0, _ => none
        | k + 1, st =>
          let (t?, st) := peekToken ctx st
          match t? with
          | none => none
          | some t =>
            if stxIsAtom t (s% "in") then some (tokenFn ctx st).popSyntax
            else if hasLeadingNewline t && Nat.beq (peekedTokCol st) 0 then none
            else skipToIn k (tokenFn ctx st).popSyntax
      match skipToIn 24 s1 with
      | some sIn => tacticRec stopAtFocus false ctx sIn
      | none => (s1.restore oSz oPos oBytes).mkUnexpectedError (s% "expected tactic")
  else if Sym.beq (kw) (s% "if") then
    -- Tactic-level `if [h :] cond then tacSeq else tacSeq`
    let s := (tokenFn ctx s).popSyntax
    let rec skipToThen : Nat → ParserState → ParserState
      | 0, st => st
      | k + 1, st =>
        bindPeek ctx st fun t? st =>
          match t? with
          | none => st
          | some t =>
            if stxIsAtom t (s% "then") then (tokenFn ctx st).popSyntax
            else skipToThen k (tokenFn ctx st).popSyntax
    let s := skipToThen 64 s
    let s := tacticRec false false ctx s
    if s.hasError then s else
    let s :=
      bindPeek ctx s fun e? s =>
        if tokIsAtom e? (s% "else") then
          tacticRec false false ctx (tokenFn ctx s).popSyntax
        else s
    if s.hasError then s else
    (s.shrinkStack iniSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.macroCall [Syntax.mkSimpleAtomF (s% "if")])
  else
    match tryLeadNotationRules termRec kw ctx.env.notations ctx s with
    | some sHit => sHit
    | none =>
      if Sym.beq kw (s% "next") || Sym.beq kw (s% "case'") then
        let s := tokenFn ctx s
        let s := manySameLineBinderIdentFn ctx s
        let s := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s
        let s := tacticRec true false ctx s
        s.mkNode SyntaxKindF.tacticCase iniSz
      else if isKnownMathlibTactic kw then
        let s := tokenFn ctx s
        let tacCol := s.currLineIndent
        let s := consumeBalancedTacticArgsLoop tacCol ctx s 0 256
        s.mkNode SyntaxKindF.macroCall iniSz
      else
        s.mkUnexpectedError (s% "expected tactic")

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
    let s := skipTacticConfigMods termRec ctx s 4
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticExact iniSz
  else if Sym.beq (kw) (s% "apply") then
    let s := tokenFn ctx s
    let s := skipTacticConfigMods termRec ctx s 8
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticApply iniSz
  else if Sym.beq (kw) (s% "refine") then
    let s := tokenFn ctx s
    let s := skipTacticConfigMods termRec ctx s 4
    let s := withPrecFn 0 termRec ctx s
    s.mkNode SyntaxKindF.tacticRefine iniSz
  else if Sym.beq (kw) (s% "rfl") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticRfl iniSz
  else if Sym.beq (kw) (s% "decide") || Sym.beq (kw) (s% "native_decide") then
    let s := tokenFn ctx s
    let s := skipTacticConfigMods termRec ctx s 4
    s.mkNode SyntaxKindF.tacticDecide iniSz
  else if Sym.beq (kw) (s% "norm_num") then
    let s := tokenFn ctx s
    let s := skipTacticConfigMods termRec ctx s 8
    let s :=
      let aSz := s.stackSize
      let s1 := optionalFn (fun c st =>
        let st := symbolFn (s% "[") c st
        if st.hasError then st else
        let st := sepByRwRuleCommaFn termRec c st
        if st.hasError then st else
        symbolFn (s% "]") c st) ctx s
      s1.shrinkStack aSz
    let s := optTacticLocationFn ctx s
    s.mkNode SyntaxKindF.tacticNormNum iniSz
  else if Sym.beq (kw) (s% "ring") || Sym.beq (kw) (s% "ring_nf") then
    let s := tokenFn ctx s
    let s := skipTacticConfigMods termRec ctx s 4
    let s :=
      let aSz := s.stackSize
      (optTacticLocationFn ctx s).shrinkStack aSz
    s.mkNode SyntaxKindF.tacticRing iniSz
  else if Sym.beq (kw) (s% "omega") || Sym.beq (kw) (s% "linarith") then
    let s := tokenFn ctx s
    let s := skipTacticConfigMods termRec ctx s 4
    let s :=
      let aSz := s.stackSize
      let s1 := optionalFn (fun c st =>
        let st := symbolFn (s% "[") c st
        if st.hasError then st else
        let st := sepByTermCommaFn termRec true c st
        if st.hasError then st else
        symbolFn (s% "]") c st) ctx s
      s1.shrinkStack aSz
    s.mkNode SyntaxKindF.tacticOmega iniSz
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
    let s := tokenFn ctx s
    let s :=
      let aSz := s.stackSize
      (optTacticLocationFn ctx s).shrinkStack aSz
    s.mkNode SyntaxKindF.tacticSplit iniSz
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
    let s := tokenFn ctx s
    let s :=
      let cSz := s.stackSize
      let s := bindPeek ctx s fun nt? s =>
        match nt? with
        | some tok =>
          if !hasLeadingNewline tok && Syntax.isOfKindF tok SyntaxKindF.numLit then
            (tokenFn ctx s).shrinkStack cSz
          else s
        | none => s
      -- Optional `with pat1 pat2 ...` (`congr 1 with k`)
      bindPeek ctx s fun w? s =>
        if tokIsAtom w? (s% "with") then
          let s1 := (tokenFn ctx s).popSyntax
          (manySameLineRcasesPatAtomFn ctx s1).shrinkStack cSz
        else s
    s.mkNode SyntaxKindF.tacticCongr iniSz
  else if Sym.beq (kw) (s% "funext") then
    let s := tokenFn ctx s
    let s := manySameLineBinderIdentFn ctx s
    s.mkNode SyntaxKindF.tacticFunext iniSz
  else if Sym.beq (kw) (s% "ext") then
    let s := tokenFn ctx s
    let s := manySameLineBinderIdentFn ctx s
    let s :=
      let cSz := s.stackSize
      let s1 := manySameLineRcasesPatAtomFn ctx s
      let s2 := s1.shrinkStack cSz
      bindPeek ctx s2 fun nt? s2 =>
        if tokIsAtom nt? (s% ":") then
          let s3 := tokenFn ctx s2
          let s4 := numLitFn ctx s3
          if s4.hasError then s2 else s4.shrinkStack cSz
        else s2
    s.mkNode SyntaxKindF.tacticExt iniSz
  else if Sym.beq (kw) (s% "sorry") || Sym.beq (kw) (s% "admit") then
    (tokenFn ctx s).mkNode SyntaxKindF.tacticSorry iniSz
  else if Sym.beq (kw) (s% "show") then
    let s := tokenFn ctx s
    let s := withPrecFn 0 termRec ctx s
    let s :=
      bindPeek ctx s fun nt? s =>
        if tokIsWord nt? (s% "from") then
          let fSz := s.stackSize
          let s1 := tokenFn ctx s
          let s2 := withPrecFn 0 termRec ctx s1
          if s2.hasError then s2 else s2.shrinkStack fSz
        else s
    s.mkNode SyntaxKindF.tacticShow iniSz
  else if Sym.beq (kw) (s% "change") then
    let s := tokenFn ctx s
    let s := withPrecFn 0 termRec ctx s
    let s :=
      let aSz := s.stackSize
      (optTacticLocationFn ctx s).shrinkStack aSz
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
        else if Sym.beq kw (s% "#") then
          -- `#adaptation_note` inside a `by` tactic block (`Equivalence.lean:371`)
          let s := (tokenFn ctx s).popSyntax
          let s :=
            bindPeek ctx s fun w? s =>
              if tokIsWord w? (s% "adaptation_note") then (tokenFn ctx s).popSyntax else s
          s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.macroCall [Syntax.mkSimpleAtomF (s% "#")])
        else if Sym.beq kw (s% "{") then
          -- Lean 4 brace-focused tactic block `{ tacSeq }`
          let s := tokenFn ctx s
          let s := tacticRec false false ctx s
          let s := symbolFn (s% "}") ctx s
          s.mkNode SyntaxKindF.tacticParen iniSz
        else if Sym.beq kw (s% "·") || Sym.beq kw (s% ".") then
          let s := tokenFn ctx s
          -- Advance `currLineIndent` by 2 when the focused tactic starts on the SAME line as `·`,
          -- so `· refine ...\n  simpa ...` doesn't mistake the aligned next tactic for a multiline arg!
          let (nt?, s) := peekToken ctx s
          let s := match nt? with
            | some ntok =>
              if !hasLeadingNewline ntok then
                { s with currLineIndent := Nat.add s.currLineIndent 2 }
              else s
            | none => s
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
          let s := manySameLineRcasesPatAtomFn ctx s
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
      -- Support both `<;> tac` and `<;> [tac1; tac2; ...]` tactic focus lists!
      let (afterComb?, s) := peekToken ctx s
      let s :=
        if tokIsAtom afterComb? (s% "[") then
          let lSz := s.stackSize
          let s := (tokenFn ctx s).popSyntax
          let rec tacListLoop : Nat → ParserState → ParserState
            | 0, st => st
            | k + 1, st =>
              bindPeek ctx st fun t? st =>
                if tokIsAtom t? (s% "]") then (tokenFn ctx st).popSyntax
                else if tokIsAtom t? (s% ";") || tokIsAtom t? (s% ",") then
                  tacListLoop k (tokenFn ctx st).popSyntax
                else
                  let st1 := tacticRec false true ctx st
                  if st1.hasError then st1 else tacListLoop k st1
          let s := tacListLoop 64 s
          if s.hasError then s else
          (s.shrinkStack lSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.tacticSeq [])
        else
          tacticRec stopAtFocus true ctx s
      s.mkNode SyntaxKindF.tacticAndThen iniSz
    else
      s

def manyTacticStepLoop (termRec : ParserFn) (tacticRec : Bool → Bool → ParserFn)
    (stopAtFocus : Bool) (minTacCol : Nat) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let (preTok?, s) := peekToken ctx s
    let hadSemi := tokIsAtom preTok? (s% ";")
    let st := if hadSemi then (tokenFn ctx s).popSyntax else s
    let (nextT?, st) := peekToken ctx st
    let dedentedOut :=
      if hadSemi then false
      else match nextT? with
        | some nt => hasLeadingNewline nt && Nat.blt (peekedTokCol st) minTacCol
        | none => false
    let s' :=
      if dedentedOut then
        st.mkUnexpectedError (s% "end of tactic block")
      else if stopAtFocus && !hadSemi then
        if isFocusOrCaseToken nextT? then st.mkUnexpectedError (s% "end of focused tactic block")
        else tacticSeqCoreStep termRec tacticRec stopAtFocus ctx st
      else
        tacticSeqCoreStep termRec tacticRec stopAtFocus ctx st
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyTacticStepLoop termRec tacticRec stopAtFocus minTacCol ctx s' fuel

def tacticSeqCoreBody (termRec : ParserFn) (tacticRec : Bool → Bool → ParserFn)
    (stopAtFocus : Bool) (singleStep : Bool) : ParserFn :=
  if singleStep then
    tacticSeqCoreStep termRec tacticRec stopAtFocus
  else
    fun ctx s =>
      let iniSz := s.stackSize
      let outerIndent := s.currLineIndent
      let (ft?, s) := peekToken ctx s
      -- Lean 4 off-side rule for `by` blocks:
      -- * If first tactic is on a new line (`by\n  tac1`), block requires `col >= firstTacCol`.
      -- * If first tactic is inline (`by tac1`), subsequent newline tactics require `col > outerIndent`
      --   (so `haveI := by unfold ...; infer_instance\n  body` stops cleanly before `body`!).
      let minTacCol := match ft? with
        | some ft =>
          if hasLeadingNewline ft then peekedTokCol s
          else if stopAtFocus then outerIndent
          else Nat.add outerIndent 1
        | none => outerIndent
      let s := tacticSeqCoreStep termRec tacticRec stopAtFocus ctx s
      if s.hasError then s else
      let s := manyTacticStepLoop termRec tacticRec stopAtFocus minTacCol ctx s parseFuel
      s.mkNode SyntaxKindF.tacticSeq iniSz

/-- Parse a tactic sequence or single combinator step, structurally recursive on `fuel : Nat`. -/
def tacticSeqCore (termRec : ParserFn) (stopAtFocus : Bool) (singleStep : Bool) : Nat → ParserFn
  | 0 => fun _ s => s.mkUnexpectedError (s% "parser fuel exhausted in tactic")
  | fuel + 1 =>
    tacticSeqCoreBody termRec (fun sf ss => tacticSeqCore termRec sf ss fuel) stopAtFocus singleStep

/-- Parse a tactic sequence, structurally recursive on `fuel : Nat`. -/
def tacticSeqStep (termRec : ParserFn) (fuel : Nat) : ParserFn :=
  tacticSeqCore termRec false false fuel

/-- Parse one or more `| pat1, pat2` pattern alternatives sharing an `=> rhs` branch
    (supporting multi-pattern or-arms `| true | false => rfl`).
    Pushes one `SyntaxKindF.matchAlt` node per `|` alternative onto `s.stxStack`! -/
def collectOrMatchPatsLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState)
    (revPats : List Stx) : Nat → List Stx × ParserState
  | 0 => (revPats.reverse, s)
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      if tokIsAtom tok? (s% "|") then
        let s := (symbolFn (s% "|") ctx s).popSyntax
        let pSz := s.stackSize
        let s := sepBy1TermCommaFn termRec false ctx s
        if s.hasError then (revPats.reverse, s)
        else
          let patNull := s.stxStack.back
          let s := s.shrinkStack pSz
          collectOrMatchPatsLoop termRec ctx s (patNull :: revPats) fuel
      else
        (revPats.reverse, s)

def pushExpandedMatchAlts (barTok arrowTok rhsStx : Stx) (s : ParserState) : List Stx → ParserState
  | [] => s
  | patsNode :: rest =>
    let altNode := Syntax.mkNodeListF SyntaxKindF.matchAlt [barTok, patsNode, arrowTok, rhsStx]
    pushExpandedMatchAlts barTok arrowTok rhsStx (s.pushSyntax altNode) rest

/-- Parse a `| pat1, pat2 [| pat3 =>] rhs` branch of a `match` expression. -/
def matchAltFn (termRec : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let s := symbolFn (s% "|") ctx s
  if s.hasError then s else
  let barTok := s.stxStack.back
  let s := sepBy1TermCommaFn termRec false ctx s
  if s.hasError then s else
  let firstPats := s.stxStack.back
  bindPeek ctx s fun tok? s =>
    if tokIsAtom tok? (s% "|") then
      let (extraPats, s) := collectOrMatchPatsLoop termRec ctx s [] 64
      if s.hasError then s else
      let s := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s
      if s.hasError then s else
      let arrowTok := s.stxStack.back
      let s := withPrecFn 0 termRec ctx s
      if s.hasError then s else
      let rhsStx := s.stxStack.back
      let s := s.shrinkStack iniSz
      pushExpandedMatchAlts barTok arrowTok rhsStx s (firstPats :: extraPats)
    else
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

def manyMatchAltFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyMatchAltLoop termRec ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order structure field assignment `field [binders*] := val` (supporting `__ := base`,
    `1.arr := val`, trailing `..`, shorthand punning `field`, and binders `f x := val`). -/
def structFieldAssignFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let fSz := s.stackSize
  bindPeek ctx s fun tok? s =>
    match tok? with
    | some tok =>
      if stxIsAtom tok (s% "}") || stxIsAtom tok (s% ",") || stxIsAtom tok (s% ";") then
        s.mkUnexpectedError (s% "end of structure fields")
      else if stxIsAtom tok (s% "..") then
        -- Structure pattern wildcard `{ a := x, .. }`
        let s := (tokenFn ctx s).popSyntax
        let s := s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "_rest")))
        let s := s.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))
        let s := s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
        s.mkNode SyntaxKindF.structFieldAssign fSz
      else
        -- Field name: ident OR multi-segment numeric projection path like `1.arr` / `2.1.val`
        let s :=
          if Syntax.isOfKindF tok SyntaxKindF.numLit then
            let rec skipFieldPath : Nat → ParserState → ParserState
              | 0, st => st
              | k + 1, st =>
                bindPeek ctx st fun d? st =>
                  if tokIsAtom d? (s% ".") then
                    let st1 := (tokenFn ctx st).popSyntax
                    bindPeek ctx st1 fun seg? st1 =>
                      match seg? with
                      | some stok =>
                        if Syntax.isOfKindF stok SyntaxKindF.numLit || stxIsIdent stok then
                          skipFieldPath k (tokenFn ctx st1).popSyntax
                        else st1
                      | none => st1
                  else st
            let s1 := skipFieldPath 8 (tokenFn ctx s).popSyntax
            s1.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "_proj")))
          else identFn ctx s
        if s.hasError then s else
        let fieldId := s.stxStack.back
        bindPeek ctx s fun afterId? s =>
          if tokIsAtom afterId? (s% ":=") then
            let s := symbolFn (s% ":=") ctx s
            let s := withPrecFn 0 termRec ctx s
            s.mkNode SyntaxKindF.structFieldAssign fSz
          else if tokIsAtom afterId? (s% ",") || tokIsAtom afterId? (s% ";") ||
                  tokIsAtom afterId? (s% "}") ||
                  (match afterId? with | some t => hasLeadingNewline t | none => true) then
            -- Shorthand field punning `{ x, y }` => `{ x := x, y := y }`
            let s := s.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))
            let s := s.pushSyntax fieldId
            s.mkNode SyntaxKindF.structFieldAssign fSz
          else
            -- Field with binders `{ toFun x := ... }`, `{ symm _ _ := ... }`
            let bSz := s.stackSize
            let s := manySimpleOrBracketedBinderFn termRec ctx s
            if s.hasError then s else
            let bindersNode := s.stxStack.back
            let s := s.shrinkStack bSz
            let s := symbolFn (s% ":=") ctx s
            if s.hasError then s else
            let s := withPrecFn 0 termRec ctx s
            if s.hasError then s else
            let valStx := s.stxStack.back
            let s := s.popSyntax
            let wrappedVal :=
              if (Syntax.getArgs bindersNode).isEmpty then valStx
              else Syntax.mkNodeListF SyntaxKindF.funTerm
                [Syntax.mkSimpleAtomF (s% "fun"), bindersNode, Syntax.mkSimpleAtomF (s% "=>"), valStx]
            (s.pushSyntax wrappedVal).mkNode SyntaxKindF.structFieldAssign fSz
    | none => s.mkUnexpectedError (s% "end of structure fields")

/-- Parse structure field assignments separated by `,`, `;`, OR a leading newline (`\n`)! -/
def sepByFieldAssignCommaLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s
      | some tok =>
        if stxIsAtom tok (s% "}") then s
        else if stxIsAtom tok (s% ",") || stxIsAtom tok (s% ";") then
          let sepIniSz := s.stackSize
          let sSep := (tokenFn ctx s).shrinkStack sepIniSz
          bindPeek ctx sSep fun afterSep? sSep =>
            if tokIsAtom afterSep? (s% "}") then sSep
            else
              let pIniSz := sSep.stackSize
              let pIniPos := sSep.pos
              let pIniBytes := sSep.remBytes
              let sElem := structFieldAssignFn termRec ctx sSep
              if sElem.hasError then
                if Nat.beq sElem.pos pIniPos then sElem.restore pIniSz pIniPos pIniBytes else sElem
              else
                sepByFieldAssignCommaLoop termRec ctx sElem fuel
        else if hasLeadingNewline tok then
          let pIniSz := s.stackSize
          let pIniPos := s.pos
          let pIniBytes := s.remBytes
          let sElem := structFieldAssignFn termRec ctx s
          if sElem.hasError then
            if Nat.beq sElem.pos pIniPos then sElem.restore pIniSz pIniPos pIniBytes else sElem
          else
            sepByFieldAssignCommaLoop termRec ctx sElem fuel
        else s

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
  let skipBalancedQuoteBody : ParserFn := fun c st =>
    let rec go : Nat → Nat → ParserState → ParserState
      | 0, _, sCur => sCur
      | k + 1, d, sCur =>
        bindPeek c sCur fun t? sCur =>
          match t? with
          | none => sCur
          | some t =>
            if Nat.beq d 0 && stxIsAtom t (s% ")") then sCur
            else if stxIsAtom t (s% "(") || stxIsAtom t (s% "`(") || stxIsAtom t (s% "[") ||
                    stxIsAtom t (s% "{") || stxIsAtom t (s% "⟨") || stxIsAtom t (s% "⦃") ||
                    stxIsAtom t (s% "#[") then
              go k (Nat.add d 1) (tokenFn c sCur).popSyntax
            else if stxIsAtom t (s% ")") || stxIsAtom t (s% "]") || stxIsAtom t (s% "}") ||
                    stxIsAtom t (s% "⟩") || stxIsAtom t (s% "⦄") then
              go k (Nat.sub d 1) (tokenFn c sCur).popSyntax
            else
              go k d (tokenFn c sCur).popSyntax
    let s1 := go 512 0 st
    s1.pushSyntax (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
  let parseSyntaxQuoteBody : ParserFn := fun c st =>
    let structuredAttempt : ParserFn := fun c1 st1 =>
      let tryCatPrefix : ParserFn := fun c2 st2 =>
        (identFn c2 st2).bindState fun st2 =>
          if st2.hasError then st2 else
          (symbolFn (s% "|") c2 st2).bindState fun st2 =>
            if st2.hasError then st2 else
            st2.popSyntax
      let noCatPrefix : ParserFn := fun _ st2 =>
        st2.pushSyntax (Syntax.mkSimpleIdentF FName.anon)
      (tryOrElseFn tryCatPrefix noCatPrefix c1 st1).bindState fun st1 =>
        let catId := Syntax.getIdF st1.stxStack.back
        let st1 := st1.popSyntax
        let sBody :=
          if catId == FName.simple (s% "tactic") then
            tryOrElseFn (tacticSeqCore termRec false true tacticFuel) (withPrecFn 0 termRec) c1 st1
          else
            withPrecFn 0 termRec c1 st1
        if sBody.hasError then sBody else
        -- Require `)` immediately so partial parses fall back cleanly to balanced syntax quote!
        bindPeek c1 sBody fun nt? sBody =>
          if tokIsAtom nt? (s% ")") then sBody
          else sBody.mkUnexpectedError (s% "expected ) in syntax quote")
    tryOrElseFn structuredAttempt skipBalancedQuoteBody c st
  if Sym.beq (sym) (s% "$") then
    let iniSz := s.stackSize
    (symbolFn (s% "$") ctx s).bindState fun s =>
      bindPeek ctx s fun next? s =>
        if tokIsAtom (next?) (s% "(") then
          (symbolFn (s% "(") ctx s).bindState fun s =>
          (withPrecFn 0 termRec ctx s).bindState fun s =>
          (symbolFn (s% ")") ctx s).bindState fun s =>
            if s.hasError then s else
            let innerStx := s.stxStack.getD (iniSz + 2)
            let s := s.shrinkStack (iniSz + 1)
            (s.pushSyntax innerStx).mkNode SyntaxKindF.antiquotTerm iniSz
        else if tokIsAtom (next?) (s% "[") then
          -- Splice antiquotation `$[ ... ]?` / `$[ ... ]*`
          let s := (tokenFn ctx s).popSyntax
          let rec skipSplice : Nat → Nat → ParserState → ParserState
            | 0, _, sCur => sCur
            | k + 1, d, sCur =>
              bindPeek ctx sCur fun t? sCur =>
                match t? with
                | none => sCur
                | some t =>
                  if Nat.beq d 0 && stxIsAtom t (s% "]") then (tokenFn ctx sCur).popSyntax
                  else if stxIsAtom t (s% "[") || stxIsAtom t (s% "(") || stxIsAtom t (s% "{") then
                    skipSplice k (Nat.add d 1) (tokenFn ctx sCur).popSyntax
                  else if stxIsAtom t (s% "]") || stxIsAtom t (s% ")") || stxIsAtom t (s% "}") then
                    skipSplice k (Nat.sub d 1) (tokenFn ctx sCur).popSyntax
                  else skipSplice k d (tokenFn ctx sCur).popSyntax
          let s := skipSplice 128 0 s
          let s := bindPeek ctx s fun mod? s =>
            if tokIsAtom mod? (s% "?") || tokIsAtom mod? (s% "*") || tokIsAtom mod? (s% "+") then
              (tokenFn ctx s).popSyntax
            else s
          (s.shrinkStack iniSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
        else if tokIsAtom (next?) (s% "_") then
          let s := (tokenFn ctx s).popSyntax
          let s := bindPeek ctx s fun c? s =>
            if tokIsAtom c? (s% ":") then ((tokenFn ctx s).popSyntax |> identFn ctx).popSyntax else s
          (s.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "_")))).mkNode SyntaxKindF.antiquotTerm iniSz
        else
          (identFn ctx s).bindState fun s =>
            if s.hasError then s else
            -- Optional `:ident` syntax-category annotation (`$x:ident`, `$p:binderPred`)
            let s := bindPeek ctx s fun c? s =>
              match c? with
              | some ctok =>
                if stxIsAtom ctok (s% ":") && hasNoSpaceBefore s ctok then
                  let s1 := (tokenFn ctx s).popSyntax
                  let s2 := identFn ctx s1
                  if s2.hasError then s else s2.popSyntax
                else s
              | none => s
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
      if s.hasError then s else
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
          ⟨⟨exStx :: restRev, iniSz + 1⟩, sFinal.lhsPrec, sFinal.pos, sFinal.remBytes, sFinal.cache, sFinal.errorMsg, sFinal.lastTokStop, sFinal.currLineIndent⟩
        else
          let bodyWithConds := foldArrowConds emptyVPref bodyStx allConds
          let newBinders := Syntax.mkNullNode (Array.mk cleanBinders)
          let forallNode := Syntax.mkNodeListF SyntaxKindF.forallTerm
            [kwTok, newBinders, commaTok, vPref, bodyWithConds]
          ⟨⟨forallNode :: restRev, iniSz + 1⟩, sFinal.lhsPrec, sFinal.pos, sFinal.remBytes, sFinal.cache, sFinal.errorMsg, sFinal.lastTokStop, sFinal.currLineIndent⟩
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
                      ⟨⟨newBinders :: kwTok :: restRev, iniSz + 2⟩, s.lhsPrec, s.pos, s.remBytes, s.cache, s.errorMsg, s.lastTokStop, s.currLineIndent⟩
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
        -- For `let rec @[specialize] ...` / `let rec @[implicit_reducible] ...` in `Init`, allow
        -- standard Lean compiler attrs after trying substructural `letPrefixFn` atomically!
        let sPref :=
          if isRec then
            let pSz := s.stackSize
            let pPos := s.pos
            let pBytes := s.remBytes
            let sTry := letPrefixFn ctx s
            if !sTry.hasError then sTry
            else
              let sClean := sTry.restore pSz pPos pBytes
              let rec skipRecAttrs : Nat → ParserState → ParserState
                | 0, st => st
                | k + 1, st =>
                  bindPeek ctx st fun at? st =>
                    if tokIsAtom at? (s% "@[") then
                      let st1 := (tokenFn ctx st).popSyntax
                      let rec skipBal : Nat → Nat → ParserState → ParserState
                        | 0, _, sc => sc
                        | m + 1, d, sc =>
                          bindPeek ctx sc fun tk? sc =>
                            match tk? with
                            | none => sc
                            | some tk =>
                              if Nat.beq d 0 && stxIsAtom tk (s% "]") then (tokenFn ctx sc).popSyntax
                              else if stxIsAtom tk (s% "[") || stxIsAtom tk (s% "(") || stxIsAtom tk (s% "{") then
                                skipBal m (Nat.add d 1) (tokenFn ctx sc).popSyntax
                              else if stxIsAtom tk (s% "]") || stxIsAtom tk (s% ")") || stxIsAtom tk (s% "}") then
                                skipBal m (Nat.sub d 1) (tokenFn ctx sc).popSyntax
                              else skipBal m d (tokenFn ctx sc).popSyntax
                      skipRecAttrs k (skipBal 128 0 st1)
                    else st
              (skipRecAttrs 8 sClean).pushSyntax (Syntax.mkNodeF SyntaxKindF.binderPrefix .snil)
          else letPrefixFn ctx s
        sPref.bindState fun s =>
          if s.hasError then s else
          bindPeek ctx s fun patTok? s =>
            if tokIsAtom (patTok?) (s% "⟨") || tokIsAtom (patTok?) (s% "[") || tokIsAtom (patTok?) (s% "(") then
              -- Destructuring `let ⟨a, b⟩ := e; body`, `let [a, b] := l; body`, `let (a, b) := p; body`
              let sPat := withPrecFn argPrec termRec ctx s
              sPat.bindState fun s =>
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

/-- Consume optional `match` options `(generalizing := ...)` / `(motive := ...)`. -/
def skipMatchOptionsLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      if tokIsAtom tok? (s% "(") then
        let iniSz := s.stackSize
        let iniPos := s.pos
        let iniBytes := s.remBytes
        let s1 := tokenFn ctx s
        let s2 := identFn ctx s1
        if s2.hasError then s2.restore iniSz iniPos iniBytes
        else
          let s3 := symbolFn (s% ":=") ctx s2
          if s3.hasError then s3.restore iniSz iniPos iniBytes
          else
            let s4 := withPrecFn 0 termRec ctx s3
            if s4.hasError then s4.restore iniSz iniPos iniBytes
            else
              let s5 := symbolFn (s% ")") ctx s4
              if s5.hasError then s5.restore iniSz iniPos iniBytes
              else skipMatchOptionsLoop termRec ctx (s5.shrinkStack iniSz) fuel
      else s

/-- Parse one `match` discriminant: either `h : term` or plain `term`. -/
def matchDiscrFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let namedDiscr : ParserFn := fun c st =>
    let dSz := st.stackSize
    let st := identFn c st
    if st.hasError then st else
    let st := symbolFn (s% ":") c st
    if st.hasError then st else
    withPrecFn 0 termRec c (st.shrinkStack dSz)
  tryOrElseFn namedDiscr (withPrecFn 0 termRec) ctx s

def sepByMatchDiscrCommaLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let sepIniSz := s.stackSize
    let sepIniPos := s.pos
    let sepIniBytes := s.remBytes
    let sSep := symbolFn (s% ",") ctx s
    if sSep.hasError then
      if Nat.beq sSep.pos sepIniPos then sSep.restore sepIniSz sepIniPos sepIniBytes else sSep
    else
      let sElem := matchDiscrFn termRec ctx (sSep.shrinkStack sepIniSz)
      if sElem.hasError then sElem
      else sepByMatchDiscrCommaLoop termRec ctx sElem fuel

def sepBy1MatchDiscrFn (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := matchDiscrFn termRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (sepByMatchDiscrCommaLoop termRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Parse one extended binder item inside a Mathlib big-operator (`∑`, `∏`, `⋃`, `⋂`, `⨆`, `⨅`, `∫`, `∀ᶠ`, `∃!`). -/
def skipBigOpBindersLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s
      | some tok =>
        if stxIsAtom tok (s% ",") then s
        else if stxIsAtom tok (s% "(") || stxIsAtom tok (s% "{") ||
                stxIsAtom tok (s% "⦃") || stxIsAtom tok (s% "[") then
          let bSz := s.stackSize
          let bPos := s.pos
          let bBytes := s.remBytes
          let s1 := bracketedBinderFn termRec ctx s
          if !s1.hasError then
            skipBigOpBindersLoop termRec ctx (s1.shrinkStack bSz) fuel
          else
            -- Pattern/term inside parens like `(a, b) ∈ s`
            let s2 := withPrecFn argPrec termRec ctx (s1.restore bSz bPos bBytes)
            if s2.hasError then s2.restore bSz bPos bBytes
            else skipBigOpBindersLoop termRec ctx (s2.shrinkStack bSz) fuel
        else if stxIsAtom tok (s% ":") then
          let bSz := s.stackSize
          let s1 := (tokenFn ctx s).popSyntax
          let s2 := withPrecFn 0 termRec ctx s1
          if s2.hasError then s2 else skipBigOpBindersLoop termRec ctx (s2.shrinkStack bSz) fuel
        else if stxIsAtom tok (s% "with") || stxIsAtom tok (s% "in") then
          let bSz := s.stackSize
          let s1 := (tokenFn ctx s).popSyntax
          let s2 := withPrecFn 0 termRec ctx s1
          if s2.hasError then s2 else skipBigOpBindersLoop termRec ctx (s2.shrinkStack bSz) fuel
        else if match tok with | .atom _ asym => isBinderRelOp asym | _ => false then
          let bSz := s.stackSize
          let s1 := (tokenFn ctx s).popSyntax
          let s2 := withPrecFn 0 termRec ctx s1
          if s2.hasError then s2 else skipBigOpBindersLoop termRec ctx (s2.shrinkStack bSz) fuel
        else if stxIsIdent tok || stxIsAtom tok (s% "_") then
          let s1 := (tokenFn ctx s).popSyntax
          skipBigOpBindersLoop termRec ctx s1 fuel
        else if stxIsAtom tok (s% "⟨") then
          let bSz := s.stackSize
          let s1 := withPrecFn argPrec termRec ctx s
          if s1.hasError then s1 else skipBigOpBindersLoop termRec ctx (s1.shrinkStack bSz) fuel
        else s

/-- Parse a Mathlib big-operator binder term (`∑ i ∈ s, f i`, `∏ x : Fin n, f x`,
    `⋃ i, s i`, `⨆ i ≤ n, f i`, `∫ x in s, f x ∂μ`, `∀ᶠ x in l, P x`, `∃! x, P x`). -/
def leadTermBigOp (termRec : ParserFn) (sym : Sym) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s := tokenFn ctx s
  let s := skipBigOpBindersLoop termRec ctx s 64
  if s.hasError then s else
  let s := symbolFn (s% ",") ctx s
  if s.hasError then s else
  let s := withPrecFn 0 termRec ctx s
  if s.hasError then s else
  let bodyStx := s.stxStack.back
  -- Optional trailing `∂ measure` on integrals (`∫`, `∫⁻`, `⨍`, `⨏`)
  let s :=
    if Sym.beq sym (s% "∫") || Sym.beq sym (s% "∫⁻") ||
       Sym.beq sym (s% "⨍") || Sym.beq sym (s% "⨏") then
      bindPeek ctx s fun mTok? s =>
        if tokIsAtom mTok? (s% "∂") then
          let mSz := s.stackSize
          let s1 := (tokenFn ctx s).popSyntax
          let s2 := withPrecFn argPrec termRec ctx s1
          if s2.hasError then s2 else s2.shrinkStack mSz
        else s
    else s
  let s := s.shrinkStack iniSz
  s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm
    [Syntax.mkSimpleIdentF (FName.mkStr2 (s% "_bigOp") sym), bodyStx])

/-- Parse a `fun` / `λ` lambda term supporting standard binders, pattern-matching `fun | p => e`,
    and destructuring patterns `fun ⟨a, b⟩ ↦ ...`, `fun (a, b) => ...`, `fun (.mk x) => ...`. -/
def parseFunBinderOrPat (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) :
    Option (Bool × Stx × ParserState) :=
  bindPeek ctx s fun tok? s =>
    match tok? with
    | none => none
    | some tok =>
      if stxIsAtom tok (s% "=>") || stxIsAtom tok (s% "↦") || stxIsAtom tok (s% ",") then none
      else
        let iniSz := s.stackSize
        let iniPos := s.pos
        let iniBytes := s.remBytes
        let sB := simpleOrBracketedBinderFn termRec ctx s
        if !sB.hasError then
          let bStx := sB.stxStack.back
          some (true, bStx, sB.shrinkStack iniSz)
        else
          -- Try destructuring pattern (`⟨a, b⟩`, `(a, b)`, `{..}`, `{a := x, ..}`, `.ctor`, numLit)
          let sRest := sB.restore iniSz iniPos iniBytes
          if stxIsAtom tok (s% "⟨") || stxIsAtom tok (s% "(") || stxIsAtom tok (s% "{") ||
             stxIsAtom tok (s% ".") || Syntax.isOfKindF tok SyntaxKindF.numLit then
            let sP := withPrecFn argPrec termRec ctx sRest
            if !sP.hasError then
              let pStx := sP.stxStack.back
              some (false, pStx, sP.shrinkStack iniSz)
            else none
          else none

def collectFunBindersLoop (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState)
    (revItems : List (Bool × Stx)) : Nat → List (Bool × Stx) × ParserState
  | 0 => (revItems.reverse, s)
  | fuel + 1 =>
    match parseFunBinderOrPat termRec ctx s with
    | some (isB, stx, s') => collectFunBindersLoop termRec ctx s' ((isB, stx) :: revItems) fuel
    | none => (revItems.reverse, s)

def wrapFunItems (kwTok arrowTok bodyStx : Stx) : List (Bool × Stx) → Nat → Stx
  | [], _ => bodyStx
  | (true, bStx) :: rest, idx =>
    -- Group consecutive plain binders into one `funTerm` when all items are plain binders
    let inner := wrapFunItems kwTok arrowTok bodyStx rest idx
    Syntax.mkNodeListF SyntaxKindF.funTerm [kwTok, Syntax.mkNodeListF SyntaxKindF.nullKind [bStx], arrowTok, inner]
  | (false, patStx) :: rest, idx =>
    let pName := FName.mkNat (FName.simple (s% "_pat")) idx
    let pIdStx := Syntax.mkSimpleIdentF pName
    let bNode := Syntax.mkNodeListF SyntaxKindF.explicitBinder
      [Syntax.mkNodeF SyntaxKindF.binderPrefix .snil, Syntax.mkNodeListF SyntaxKindF.nullKind [pIdStx],
       Syntax.mkNodeF SyntaxKindF.valuePrefix .snil, Syntax.mkNullNodeF .snil]
    let inner := wrapFunItems kwTok arrowTok bodyStx rest (idx + 1)
    let altNode := Syntax.mkNodeListF SyntaxKindF.matchAlt
      [Syntax.mkSimpleAtomF (s% "|"), Syntax.mkNodeListF SyntaxKindF.nullKind [patStx], arrowTok, inner]
    let matchNode := Syntax.mkNodeListF SyntaxKindF.matchTerm
      [Syntax.mkSimpleAtomF (s% "match"), Syntax.mkNodeListF SyntaxKindF.nullKind [pIdStx],
       Syntax.mkSimpleAtomF (s% "with"), Syntax.mkNodeListF SyntaxKindF.nullKind [altNode]]
    Syntax.mkNodeListF SyntaxKindF.funTerm [kwTok, Syntax.mkNodeListF SyntaxKindF.nullKind [bNode], arrowTok, matchNode]

def allPlainBinders : List (Bool × Stx) → Bool
  | [] => true
  | (true, _) :: rest => allPlainBinders rest
  | (false, _) :: _ => false

def extractPlainBinders : List (Bool × Stx) → List Stx
  | [] => []
  | (_, s) :: rest => s :: extractPlainBinders rest

def leadTermFun (termRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (tokenFn ctx s).bindState fun s =>
    let kwTok := s.stxStack.back
    bindPeek ctx s fun next? s =>
      if tokIsAtom next? (s% "|") then
        -- Pattern-matching lambda `fun | p1 => e1 | p2 => e2`
        (many1MatchAltFn termRec ctx s).bindState fun s =>
          if s.hasError then s else
          let altsNode := s.stxStack.back
          let s := s.shrinkStack iniSz
          let pIdStx := Syntax.mkSimpleIdentF (FName.simple (s% "_x"))
          let bNode := Syntax.mkNodeListF SyntaxKindF.explicitBinder
            [Syntax.mkNodeF SyntaxKindF.binderPrefix .snil, Syntax.mkNodeListF SyntaxKindF.nullKind [pIdStx],
             Syntax.mkNodeF SyntaxKindF.valuePrefix .snil, Syntax.mkNullNodeF .snil]
          let matchNode := Syntax.mkNodeListF SyntaxKindF.matchTerm
            [Syntax.mkSimpleAtomF (s% "match"), Syntax.mkNodeListF SyntaxKindF.nullKind [pIdStx],
             Syntax.mkSimpleAtomF (s% "with"), altsNode]
          s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.funTerm
            [kwTok, Syntax.mkNodeListF SyntaxKindF.nullKind [bNode], Syntax.mkSimpleAtomF (s% "=>"), matchNode])
      else
        let (items, s) := collectFunBindersLoop termRec ctx s [] 64
        if items.isEmpty then
          s.mkUnexpectedError (s% "expected binder or pattern after 'fun'")
        else
          -- Optional unparenthesized binder type annotation: `fun x : L => ...`, `fun p q : α × β ↦ ...`!
          let (items, s) :=
            bindPeek ctx s fun cTok? s =>
              if tokIsAtom cTok? (s% ":") then
                let cSz := s.stackSize
                let s1 := (symbolFn (s% ":") ctx s).popSyntax
                let s2 := valuePrefixFn ctx s1
                if s2.hasError then (items, s2)
                else
                  let bVPref := s2.stxStack.back
                  let s3 := withPrecFn 0 termRec ctx s2
                  if s3.hasError then (items, s3)
                  else
                    let bTy := s3.stxStack.back
                    let s4 := s3.shrinkStack cSz
                    let items' :=
                      if allPlainBinders items then
                        (attachTypeToBinders bVPref bTy (extractPlainBinders items)).map (fun b => (true, b))
                      else items
                    (items', s4)
              else (items, s)
          if s.hasError then s else
          (orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s).bindState fun s =>
            if s.hasError then s else
            let arrowTok := s.stxStack.back
            (withPrecFn 0 termRec ctx s).bindState fun s =>
              if s.hasError then s else
              let bodyStx := s.stxStack.back
              let s := s.shrinkStack iniSz
              if allPlainBinders items then
                -- Preserve 100% identical AST shape for normal `fun x y => body`!
                s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.funTerm
                  [kwTok, Syntax.mkNodeListF SyntaxKindF.nullKind (extractPlainBinders items), arrowTok, bodyStx])
              else
                s.pushSyntax (wrapFunItems kwTok arrowTok bodyStx items 0)

/-- Parse a balanced delimited Mathlib bracket expression (`‖x‖`, `⁅x, y⁆`, `⟪x, y⟫`, `⟦x⟧`,
    `‹T›`, `⌈x⌉`, `⌊x⌋`, `⦇x⦈`, `⦉x⦊`). Sets `ctx.inNorm := true` inside `‖ ... ‖` so closing `‖`
    is never misread as a nested argument norm in `‖f z‖ ≤ C`! -/
def leadTermMathDelim (termRec : ParserFn) (openSym closeSym : Sym) (fnName : FName)
    (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s := symbolFn openSym ctx s
  if s.hasError then s else
  let innerCtx := if Sym.beq openSym (s% "‖") then { ctx with inNorm := true } else ctx
  let s := sepBy1TermCommaFn termRec true innerCtx s
  if s.hasError then s else
  let argsNode := s.stxStack.back
  let s := symbolFn closeSym ctx s
  if s.hasError then s else
  -- Optional trailing `_R` or `_[𝕜]` subscript on inner product `⟪x, y⟫_ℝ`
  let s :=
    if Sym.beq closeSym (s% "⟫") then
      bindPeek ctx s fun nt? s =>
        if tokIsAtom nt? (s% "_") then
          let sSz := s.stackSize
          let s1 := (tokenFn ctx s).popSyntax
          let s2 := withPrecFn argPrec termRec ctx s1
          if s2.hasError then s else s2.shrinkStack sSz
        else s
    else s
  let s := s.shrinkStack iniSz
  s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm
    [Syntax.mkSimpleIdentF fnName, argsNode])

/-- Parse a lightweight Lean 4 `do` block (`do stmt1; stmt2 ...`). -/
def isDoBlockStop (tok : Stx) : Bool :=
  stxIsAtom tok (s% ")") || stxIsAtom tok (s% "]") || stxIsAtom tok (s% "}") ||
  stxIsAtom tok (s% "⟩") || stxIsAtom tok (s% "⦄") || stxIsAtom tok (s% ",") ||
  stxIsAtom tok (s% "|") || stxIsAtom tok (s% "else") || stxIsAtom tok (s% "then") ||
  stxIsAtom tok (s% "where") || stxIsAtom tok (s% "end") ||
  stxIsAtom tok (s% "def") || stxIsAtom tok (s% "theorem") || stxIsAtom tok (s% "lemma") ||
  stxIsAtom tok (s% "instance") || stxIsAtom tok (s% "structure") || stxIsAtom tok (s% "class") ||
  stxIsAtom tok (s% "inductive") || stxIsAtom tok (s% "axiom") || stxIsAtom tok (s% "abbrev") ||
  stxIsAtom tok (s% "opaque") || stxIsAtom tok (s% "namespace") || stxIsAtom tok (s% "section") ||
  stxIsAtom tok (s% "variable") || stxIsAtom tok (s% "open") || stxIsAtom tok (s% "@[") ||
  stxIsAtom tok (s% "private") || stxIsAtom tok (s% "protected")

def doStmtItemFn (termRec : ParserFn) (doRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun tok? s =>
    match tok? with
    | none => s.mkUnexpectedError (s% "end of do block")
    | some tok =>
      if isDoBlockStop tok then s.mkUnexpectedError (s% "end of do block")
      else if stxIsWord tok (s% "return") then
        let s := (tokenFn ctx s).popSyntax
        bindPeek ctx s fun nt? s =>
          match nt? with
          | some ntok =>
            if hasLeadingNewline ntok || isDoBlockStop ntok || stxIsAtom ntok (s% ";") then
              s.pushSyntax (Syntax.mkSimpleIdentF (fn% "Pure.pure"))
            else withPrecFn 0 termRec ctx s
          | none => s.pushSyntax (Syntax.mkSimpleIdentF (fn% "Pure.pure"))
      else if stxIsAtom tok (s% "let") then
        -- Handle `let [mut] pat ← e [| fallback]` or `let [mut] x [: T] := e [| fallback]`
        let lSz := s.stackSize
        let s := (tokenFn ctx s).popSyntax
        let s := bindPeek ctx s fun mt? s =>
          if tokIsWord mt? (s% "mut") then (tokenFn ctx s).popSyntax else s
        let s := withPrecFn 0 termRec ctx s
        if s.hasError then s else
        let s := bindPeek ctx s fun sep? s =>
          if tokIsAtom sep? (s% "←") || tokIsAtom sep? (s% "<-") || tokIsAtom sep? (s% ":=") then
            let s := (tokenFn ctx s).popSyntax
            let s := withPrecFn 0 termRec ctx s
            if s.hasError then s else
            let rhs := s.stxStack.back
            (s.shrinkStack lSz).pushSyntax rhs
          else if tokIsAtom sep? (s% ":") then
            let s := (tokenFn ctx s).popSyntax
            let s := withPrecFn 0 termRec ctx s
            if s.hasError then s else
            let s := orelseFn (symbolFn (s% ":=")) (orelseFn (symbolFn (s% "←")) (symbolFn (s% "<-"))) ctx s
            if s.hasError then s else
            let s := withPrecFn 0 termRec ctx s
            if s.hasError then s else
            let rhs := s.stxStack.back
            (s.shrinkStack lSz).pushSyntax rhs
          else s
        if s.hasError then s else
        -- Optional `| fallback` irrefutable-let else branch (`let some x := e | return none`)
        bindPeek ctx s fun bar? s =>
          if tokIsAtom bar? (s% "|") then
            let s1 := (tokenFn ctx s).popSyntax
            let s2 := doRec ctx s1
            if s2.hasError then s2 else
            let fb := s2.stxStack.back
            (s2.shrinkStack lSz).pushSyntax fb
          else s
      else if stxIsAtom tok (s% "if") then
        -- `if [let pat :=] cond then doStmt [else doStmt]` (else optional in `do`!)
        let iSz := s.stackSize
        let s := (tokenFn ctx s).popSyntax
        let s := bindPeek ctx s fun l? s =>
          if tokIsAtom l? (s% "let") then
            let s1 := (tokenFn ctx s).popSyntax
            let s2 := withPrecFn 0 termRec ctx s1
            if s2.hasError then s2 else
            let s3 := orelseFn (symbolFn (s% ":=")) (orelseFn (symbolFn (s% "←")) (symbolFn (s% "<-"))) ctx s2
            if s3.hasError then s3 else withPrecFn 0 termRec ctx s3
          else
            let depCond : ParserFn := fun c st =>
              (binderIdentFn c st).bindState fun st =>
              (symbolFn (s% ":") c st).bindState fun st => withPrecFn 0 termRec c st
            tryOrElseFn depCond (withPrecFn 0 termRec) ctx s
        if s.hasError then s else
        let s := symbolFn (s% "then") ctx s
        if s.hasError then s else
        let s := doRec ctx s
        if s.hasError then s else
        let s := bindPeek ctx s fun e? s =>
          if tokIsAtom e? (s% "else") then doRec ctx (tokenFn ctx s).popSyntax else s
        if s.hasError then s else
        let last := s.stxStack.back
        (s.shrinkStack iSz).pushSyntax last
      else if stxIsAtom tok (s% "match") then
        -- `match` inside a `do` block: arms are `do` blocks without repeating `do`!
        let mSz := s.stackSize
        let s := (tokenFn ctx s).popSyntax
        let s := skipMatchOptionsLoop termRec ctx s 8
        let s := sepBy1MatchDiscrFn termRec ctx s
        if s.hasError then s else
        let s := symbolFn (s% "with") ctx s
        if s.hasError then s else
        let rec doMatchAltsLoop : Nat → ParserState → ParserState
          | 0, st => st
          | k + 1, st =>
            bindPeek ctx st fun b? st =>
              if tokIsAtom b? (s% "|") then
                let st := (tokenFn ctx st).popSyntax
                let st := sepBy1TermCommaFn termRec false ctx st
                if st.hasError then st else
                let st := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx st
                if st.hasError then st else
                let st := doRec ctx st
                if st.hasError then st else doMatchAltsLoop k st
              else st
        let s := doMatchAltsLoop 64 s
        if s.hasError then s else
        let last := s.stxStack.back
        (s.shrinkStack mSz).pushSyntax last
      else if stxIsWord tok (s% "for") then
        let fSz := s.stackSize
        let s := (tokenFn ctx s).popSyntax
        let s := withPrecFn 0 termRec ctx s
        if s.hasError then s else
        let s := symbolFn (s% "in") ctx s
        if s.hasError then s else
        let s := withPrecFn 0 termRec ctx s
        if s.hasError then s else
        let s := nonReservedSymbolFn (s% "do") ctx s
        if s.hasError then s else
        let s := doRec ctx s
        if s.hasError then s else
        let body := s.stxStack.back
        (s.shrinkStack fSz).pushSyntax body
      else if stxIsWord tok (s% "unless") then
        let uSz := s.stackSize
        let s := (tokenFn ctx s).popSyntax
        let s := withPrecFn 0 termRec ctx s
        if s.hasError then s else
        let s := nonReservedSymbolFn (s% "do") ctx s
        if s.hasError then s else
        let s := doRec ctx s
        if s.hasError then s else
        let body := s.stxStack.back
        (s.shrinkStack uSz).pushSyntax body
      else
        let eSz := s.stackSize
        let s := withPrecFn 0 termRec ctx s
        if s.hasError then s else
        -- Optional `:= rhs` reassignment in `do` block (`x := v`)
        bindPeek ctx s fun eq? s =>
          if tokIsAtom eq? (s% ":=") then
            let s := (tokenFn ctx s).popSyntax
            let s := withPrecFn 0 termRec ctx s
            if s.hasError then s else
            let rhs := s.stxStack.back
            (s.shrinkStack eSz).pushSyntax rhs
          else s

def doStmtsLoop (termRec : ParserFn) (doRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s1 := optionalFn (symbolFn (s% ";")) ctx s |>.popSyntax
    let s2 := doStmtItemFn termRec doRec ctx s1
    if s2.hasError then
      s2.restore iniSz iniPos iniBytes
    else if Nat.beq s2.pos iniPos then s2
    else doStmtsLoop termRec doRec ctx s2 fuel

def doBlockStep (termRec : ParserFn) : Nat → ParserFn
  | 0 => fun _ s => s.mkUnexpectedError (s% "parser fuel exhausted in do block")
  | fuel + 1 => fun ctx s =>
    let doRec := doBlockStep termRec fuel
    let s1 := doStmtItemFn termRec doRec ctx s
    if s1.hasError then s1 else
    doStmtsLoop termRec doRec ctx s1 128

/-- Helper 4 for `leadTermFn`: delimited expressions (`(`, `{`, `⦃`, `[`, `#[`, `⟨`, Mathlib brackets)
    and `if`/`match`/`by`/`calc`. -/
def leadTermDelims (termRec : ParserFn) (tacticFuel : Nat) (sym : Sym)
    (ctx : IxParserContext) (s : ParserState) : ParserState :=
  if Sym.beq (sym) (s% "if") then
    let iniSz := s.stackSize
    (symbolFn (s% "if") ctx s).bindState fun s =>
      bindPeek ctx s fun afterIf? s =>
        if tokIsAtom afterIf? (s% "let") then
          -- `if let pat := discr then t else e`
          (symbolFn (s% "let") ctx s).bindState fun s =>
          (withPrecFn 0 termRec ctx s).bindState fun s =>
          (symbolFn (s% ":=") ctx s).bindState fun s =>
          (withPrecFn 0 termRec ctx s).bindState fun s =>
          (symbolFn (s% "then") ctx s).bindState fun s =>
          (withPrecFn 0 termRec ctx s).bindState fun s =>
          (symbolFn (s% "else") ctx s).bindState fun s =>
          (withPrecFn 0 termRec ctx s).bindState fun s =>
            if s.hasError then s else
            let elseStx := s.stxStack.back
            let thenStx := s.stxStack.getD (iniSz + 6)
            let discrStx := s.stxStack.getD (iniSz + 4)
            let patStx := s.stxStack.getD (iniSz + 2)
            let s := s.shrinkStack iniSz
            let alt1 := Syntax.mkNodeListF SyntaxKindF.matchAlt
              [Syntax.mkSimpleAtomF (s% "|"), Syntax.mkNodeListF SyntaxKindF.nullKind [patStx],
               Syntax.mkSimpleAtomF (s% "=>"), thenStx]
            let alt2 := Syntax.mkNodeListF SyntaxKindF.matchAlt
              [Syntax.mkSimpleAtomF (s% "|"), Syntax.mkNodeListF SyntaxKindF.nullKind
                [Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")]],
               Syntax.mkSimpleAtomF (s% "=>"), elseStx]
            s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.matchTerm
              [Syntax.mkSimpleAtomF (s% "match"), Syntax.mkNodeListF SyntaxKindF.nullKind [discrStx],
               Syntax.mkSimpleAtomF (s% "with"), Syntax.mkNodeListF SyntaxKindF.nullKind [alt1, alt2]])
        else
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
    (skipMatchOptionsLoop termRec ctx s 8).bindState fun s =>
    (sepBy1MatchDiscrFn termRec ctx s).bindState fun s =>
      if s.hasError then s else
      -- Optional `: returnType` before `with`
      let s :=
        bindPeek ctx s fun cTok? s =>
          if tokIsAtom cTok? (s% ":") then
            let cSz := s.stackSize
            let s1 := (tokenFn ctx s).popSyntax
            let s2 := withPrecFn 0 termRec ctx s1
            if s2.hasError then s2 else s2.shrinkStack cSz
          else s
      (symbolFn (s% "with") ctx s).bindState fun s =>
        if s.hasError then s else
        -- Allow 0 arms for empty match on uninhabited types (`match h with`) when not followed by `|`
        bindPeek ctx s fun armTok? s =>
          if tokIsAtom armTok? (s% "|") then
            (many1MatchAltFn termRec ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.matchTerm iniSz
          else
            (s.pushSyntax (Syntax.mkNullNodeF .snil)).mkNode SyntaxKindF.matchTerm iniSz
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
    let namedArgAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (symbolFn (s% "(") c st).bindState fun st =>
        if st.hasError then st else
        (binderIdentFn c st).bindState fun st =>
          if st.hasError then st else
          (symbolFn (s% ":=") c st).bindState fun st =>
            if st.hasError then st else
            (withPrecFn 0 termRec c st).bindState fun st =>
              if st.hasError then st else
              let valStx := expandCenterDots st.stxStack.back
              (symbolFn (s% ")") c st).bindState fun st =>
                if st.hasError then st else
                let st := st.shrinkStack pSz
                st.pushSyntax valStx
    let parenOpSectionAttempt : ParserFn := fun c st =>
      -- Parenthesized operator section: `(↑)`, `(↓)`, `(↥)`, `(⁻¹)`, `(+)`, `(-)`, `(*)`, etc.
      let pSz := st.stackSize
      (symbolFn (s% "(") c st).bindState fun st =>
        if st.hasError then st else
        bindPeek c st fun opTok? st =>
          match opTok? with
          | some (.atom _ opSym) =>
            if Sym.beq opSym (s% ")") || Sym.beq opSym (s% "(") || Sym.beq opSym (s% "·") then
              st.mkUnexpectedError (s% "not op section")
            else
              let st1 := (tokenFn c st).popSyntax
              (symbolFn (s% ")") c st1).bindState fun st2 =>
                if st2.hasError then st2 else
                (st2.shrinkStack pSz).pushSyntax (Syntax.mkSimpleIdentF (FName.mkStr2 (s% "_op") opSym))
          | _ => st.mkUnexpectedError (s% "not op section")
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
                    -- Support Lean 4 `(e :)` inferred-type ascription (e.g. `Init/Prelude.lean:2228`)!
                    bindPeek c st fun afterColon? st =>
                      let sTy :=
                        if tokIsAtom afterColon? (s% ")") then
                          st.pushSyntax (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
                        else
                          withPrecFn 0 termRec c st
                      sTy.bindState fun st =>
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
    tryOrElseFn depPiAttempt (tryOrElseFn namedArgAttempt (tryOrElseFn parenOpSectionAttempt parenAttempt)) ctx s
  else if Sym.beq (sym) (s% "{") || Sym.beq (sym) (s% "⦃") then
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
    let subtypeAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (symbolFn (s% "{") c st).bindState fun st =>
        if st.hasError then st else
        (binderIdentFn c st).bindState fun st =>
          if st.hasError then st else
          let idStx := st.stxStack.back
          bindPeek c st fun sep? st =>
            let sAfterAnn :=
              if tokIsAtom sep? (s% ":") then
                let s1 := (tokenFn c st).popSyntax
                withPrecFn 0 termRec c s1
              else if match sep? with | some (.atom _ a) => isBinderRelOp a | _ => false then
                let s1 := (tokenFn c st).popSyntax
                let s2 := withPrecFn 0 termRec c s1
                if s2.hasError then s2 else (s2.popSyntax).pushSyntax (Syntax.mkNullNodeF .snil)
              else
                st.pushSyntax (Syntax.mkNullNodeF .snil)
            sAfterAnn.bindState fun st =>
              if st.hasError then st else
              let tyStx := st.stxStack.back
              (symbolFn (s% "//") c st).bindState fun st =>
                if st.hasError then st else
                (withPrecFn 0 termRec c st).bindState fun st =>
                  if st.hasError then st else
                  let predStx := st.stxStack.back
                  (symbolFn (s% "}") c st).bindState fun st =>
                    if st.hasError then st else
                    let st := st.shrinkStack pSz
                    let bNode := Syntax.mkNodeListF SyntaxKindF.explicitBinder
                      [Syntax.mkNodeF SyntaxKindF.binderPrefix .snil,
                       Syntax.mkNodeListF SyntaxKindF.nullKind [idStx],
                       Syntax.mkNodeF SyntaxKindF.valuePrefix .snil, tyStx]
                    let lam := Syntax.mkNodeListF SyntaxKindF.funTerm
                      [Syntax.mkSimpleAtomF (s% "fun"), Syntax.mkNodeListF SyntaxKindF.nullKind [bNode],
                       Syntax.mkSimpleAtomF (s% "=>"), predStx]
                    st.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm
                      [Syntax.mkSimpleIdentF (fn% "Subtype"), lam])
    let structInstAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (symbolFn (s% "{") c st).bindState fun st =>
        if st.hasError then st else
        let withAttempt : ParserFn := fun c2 st2 =>
          (sepBy1TermCommaFn termRec false c2 st2).bindState fun st2 =>
            if st2.hasError then st2 else
            (symbolFn (s% "with") c2 st2).bindState fun st2 =>
              if st2.hasError then st2 else
              let st2 := st2.popSyntax
              -- If 1 base term `{ p with ... }`, unwrap single element to preserve exact AST!
              let basesNull := st2.stxStack.back
              let args := Syntax.getArgs basesNull
              if Nat.beq args.size 1 then
                (st2.popSyntax).pushSyntax (args.getD 0 .missing)
              else st2
        let noWith : ParserFn := fun _ st2 =>
          st2.pushSyntax (Syntax.mkNullNodeF .snil)
        (tryOrElseFn withAttempt noWith c st).bindState fun st =>
          -- Require `{}` OR `with` OR a field assignment with `:=` so `{a, b}` / `{x | P}` backtrack cleanly!
          let hasWith := !Syntax.isNone st.stxStack.back
          bindPeek c st fun nt? st =>
            if tokIsAtom nt? (s% "}") then
              let st := st.pushSyntax (Syntax.mkNullNodeF .snil)
              (symbolFn (s% "}") c st).bindState fun st =>
                st.mkNode SyntaxKindF.structInst pSz
            else if !hasWith then
              -- Peek ahead: must look like `ident [binders*] :=` or `num.ident :=` or `..`
              -- (so `{ symm _ _ := And.symm }`, `{ obj N := ..., map f := ... }`, `{ 1.arr := r.s }`
              -- all parse as structure literals while `{a, b}` / `{x | P}` backtrack cleanly!)
              let chkSz := st.stackSize
              let chkPos := st.pos
              let chkBytes := st.remBytes
              let rec scanToFieldEq : Nat → ParserState → Bool × ParserState
                | 0, sc => (false, sc)
                | k + 1, sc =>
                  bindPeek c sc fun tk? sc =>
                    match tk? with
                    | none => (false, sc)
                    | some tk =>
                      if stxIsAtom tk (s% ":=") then (true, sc)
                      else if stxIsAtom tk (s% "}") || stxIsAtom tk (s% "|") ||
                              stxIsAtom tk (s% ",") || stxIsAtom tk (s% "//") ||
                              stxIsAtom tk (s% ";") then (false, sc)
                      else if stxIsIdent tk || stxIsAtom tk (s% "_") || stxIsAtom tk (s% ".") ||
                              Syntax.isOfKindF tk SyntaxKindF.numLit then
                        scanToFieldEq k (tokenFn c sc).popSyntax
                      else if stxIsAtom tk (s% "(") || stxIsAtom tk (s% "{") ||
                              stxIsAtom tk (s% "[") || stxIsAtom tk (s% "⟨") ||
                              stxIsAtom tk (s% "⦃") then
                        let sc1 := bracketedBinderFn termRec c sc
                        if !sc1.hasError then scanToFieldEq k (sc1.shrinkStack sc.stackSize)
                        else (false, sc)
                      else (false, sc)
              let (looksStruct, sChk) :=
                bindPeek c st fun t0? st =>
                  match t0? with
                  | some t0 =>
                    if stxIsAtom t0 (s% "..") then (true, st)
                    else if Syntax.isOfKindF t0 SyntaxKindF.numLit then
                      let s1 := (tokenFn c st).popSyntax
                      scanToFieldEq 12 s1
                    else if stxIsIdent t0 then
                      let s1 := (tokenFn c st).popSyntax
                      scanToFieldEq 12 s1
                    else (false, st)
                  | none => (false, st)
              let st := sChk.restore chkSz chkPos chkBytes
              if !looksStruct then st.mkUnexpectedError (s% "not struct literal")
              else
                (sepByFieldAssignCommaFn termRec c st).bindState fun st =>
                (symbolFn (s% "}") c st).bindState fun st =>
                  st.mkNode SyntaxKindF.structInst pSz
            else
              (sepByFieldAssignCommaFn termRec c st).bindState fun st =>
              (symbolFn (s% "}") c st).bindState fun st =>
                st.mkNode SyntaxKindF.structInst pSz
    let setBuilderOrLitAttempt : ParserFn := fun c st =>
      let pSz := st.stackSize
      (symbolFn (s% "{") c st).bindState fun st =>
        if st.hasError then st else
        -- Parse `{ x : T | P }`, `{ x ∈ s | P }`, `{ f x | x ∈ s }`, or `{ a, b, c }`
        let setWithBarAttempt : ParserFn := fun c2 st2 =>
          let s2 :=
            let tSz := st2.stackSize
            let tPos := st2.pos
            let tBytes := st2.remBytes
            -- Try `binderIdent : T | P` or `term | P`
            let sTyped :=
              let sA := binderIdentFn c2 st2
              if sA.hasError then sA else
              let sB := symbolFn (s% ":") c2 sA
              if sB.hasError then sB else withPrecFn 0 termRec c2 sB
            if !sTyped.hasError then sTyped
            else withPrecFn 0 termRec c2 (sTyped.restore tSz tPos tBytes)
          if s2.hasError then s2 else
          let s2 := symbolFn (s% "|") c2 s2
          if s2.hasError then s2 else
          -- RHS after `|` can be a term OR comma-separated binders/predicates (`{f x | (x ∈ s) (h : ...)}`)
          let s2 := withPrecFn 0 termRec c2 s2
          if s2.hasError then s2 else
          let s2 :=
            let rec skipExtra : Nat → ParserState → ParserState
              | 0, stxS => stxS
              | k + 1, stxS =>
                bindPeek c2 stxS fun nt? stxS =>
                  if tokIsAtom nt? (s% ",") then
                    let stxS1 := (tokenFn c2 stxS).popSyntax
                    let stxS2 := withPrecFn 0 termRec c2 stxS1
                    if stxS2.hasError then stxS2 else skipExtra k stxS2
                  else stxS
            skipExtra 16 s2
          if s2.hasError then s2 else
          let predStx := s2.stxStack.back
          let s2 := symbolFn (s% "}") c2 s2
          if s2.hasError then s2 else
          (s2.shrinkStack pSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm
            [Syntax.mkSimpleIdentF (fn% "setOf"), predStx])
        let setLitAttempt : ParserFn := fun c2 st2 =>
          let s2 := sepBy1TermCommaFn termRec true c2 st2
          if s2.hasError then s2 else
          let elems := s2.stxStack.back
          let s2 := symbolFn (s% "}") c2 s2
          if s2.hasError then s2 else
          (s2.shrinkStack pSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm
            [Syntax.mkSimpleIdentF (fn% "Singleton.singleton"), elems])
        tryOrElseFn setWithBarAttempt setLitAttempt c st
    tryOrElseFn depPiAttempt
      (tryOrElseFn structInstAttempt (tryOrElseFn subtypeAttempt setBuilderOrLitAttempt)) ctx s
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
  else if Sym.beq (sym) (s% "!![") then
    -- Mathlib matrix literal `!![a, b; c, d]`
    let pSz := s.stackSize
    let s := (tokenFn ctx s).popSyntax
    let rec matRowsLoop : Nat → ParserState → ParserState
      | 0, st => st
      | k + 1, st =>
        bindPeek ctx st fun t? st =>
          if tokIsAtom t? (s% "]") then st
          else if tokIsAtom t? (s% ";") || tokIsAtom t? (s% ",") then
            matRowsLoop k (tokenFn ctx st).popSyntax
          else
            let st1 := withPrecFn 0 termRec ctx st
            if st1.hasError then st1 else matRowsLoop k st1
    let s := matRowsLoop 256 s
    if s.hasError then s else
    let s := symbolFn (s% "]") ctx s
    if s.hasError then s else
    (s.shrinkStack pSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
  else if Sym.beq (sym) (s% "|") then
    -- Absolute value `|x|` (`FirstMainTheorem.lean:75`, `ProperAction.lean:105`)!
    let iniSz := s.stackSize
    let s := symbolFn (s% "|") ctx s
    if s.hasError then s else
    let innerCtx := { ctx with inAbs := true }
    let s := withPrecFn 0 termRec innerCtx s
    if s.hasError then s else
    let innerStx := s.stxStack.back
    let s := symbolFn (s% "|") ctx s
    if s.hasError then s else
    (s.shrinkStack iniSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm
      [Syntax.mkSimpleIdentF (fn% "abs"), innerStx])
  else if Sym.beq (sym) (s% "#[") then
    let pSz := s.stackSize
    (symbolFn (s% "#[") ctx s).bindState fun s =>
      if s.hasError then s else
      (sepByTermCommaFn termRec true ctx s).bindState fun s =>
      (symbolFn (s% "]") ctx s).bindState fun s =>
        if s.hasError then s else
        let elems := s.stxStack.getD (pSz + 1)
        let s := s.shrinkStack pSz
        let listNode := Syntax.mkNodeListF SyntaxKindF.listLit
          [Syntax.mkSimpleAtomF (s% "["), elems, Syntax.mkSimpleAtomF (s% "]")]
        s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm
          [Syntax.mkSimpleIdentF (fn% "Array.mk"), listNode])
  else if Sym.beq (sym) (s% "⟨") then
    let iniSz := s.stackSize
    (symbolFn (s% "⟨") ctx s).bindState fun s =>
    (sepByTermCommaFn termRec true ctx s).bindState fun s =>
    (symbolFn (s% "⟩") ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.anonCtor iniSz
  else if Sym.beq (sym) (s% "‖") then
    leadTermMathDelim termRec (s% "‖") (s% "‖") (fn% "Norm.norm") ctx s
  else if Sym.beq (sym) (s% "⁅") then
    leadTermMathDelim termRec (s% "⁅") (s% "⁆") (fn% "Bracket.bracket") ctx s
  else if Sym.beq (sym) (s% "⟪") then
    leadTermMathDelim termRec (s% "⟪") (s% "⟫") (fn% "Inner.inner") ctx s
  else if Sym.beq (sym) (s% "⟦") then
    leadTermMathDelim termRec (s% "⟦") (s% "⟧") (fn% "Quotient.mk") ctx s
  else if Sym.beq (sym) (s% "‹") then
    leadTermMathDelim termRec (s% "‹") (s% "›") (fn% "id") ctx s
  else if Sym.beq (sym) (s% "⌈") then
    leadTermMathDelim termRec (s% "⌈") (s% "⌉") (fn% "Nat.ceil") ctx s
  else if Sym.beq (sym) (s% "⌊") then
    leadTermMathDelim termRec (s% "⌊") (s% "⌋") (fn% "Nat.floor") ctx s
  else if Sym.beq (sym) (s% "⦇") then
    leadTermMathDelim termRec (s% "⦇") (s% "⦈") (fn% "_bracket") ctx s
  else if Sym.beq (sym) (s% "⦉") then
    leadTermMathDelim termRec (s% "⦉") (s% "⦊") (fn% "_bracket") ctx s
  else if Sym.beq (sym) (s% "←") || Sym.beq (sym) (s% "<-") then
    -- Nested monadic bind lift `← getRef` inside `do` / expressions!
    let iniSz := s.stackSize
    (tokenFn ctx s).bindState fun s =>
      let s := s.popSyntax
      (withPrecFn 0 termRec ctx s).bindState fun s =>
        if s.hasError then s else
        let inner := s.stxStack.back
        (s.shrinkStack iniSz).pushSyntax inner
  else if Sym.beq (sym) (s% "-") || Sym.beq (sym) (s% "!") || Sym.beq (sym) (s% "¬") then
    let iniSz := s.stackSize
    (tokenFn ctx s).bindState fun s =>
    (withPrecFn leadPrec termRec ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.unaryOpTerm iniSz
  else if isMathlibBigOp sym then
    leadTermBigOp termRec sym ctx s
  else if isMathlibNullaryAtom sym then
    (tokenFn ctx s).bindState fun s =>
      let s := s.popSyntax
      s.pushSyntax (Syntax.mkSimpleIdentF (mathlibNullaryTarget sym))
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
      -- 2. Identifiers (with optional `.{u, v}` universe levels) + soft-keyword lead terms
      --    (`show T from/by ...`, `nomatch`, `nofun`, `haveI`, `letI`, `do`)
      | some (.ident _ _ (.str .anon word)) =>
        if Sym.beq word (s% "show") then
          let iniSz := s.stackSize
          let iniPos := s.pos
          let iniBytes := s.remBytes
          let s1 := tokenFn ctx s
          let s2 := withPrecFn 0 termRec ctx s1
          if s2.hasError then
            -- Fall back to plain identifier `show` if not followed by type + `from`/`by`
            identFn ctx (s2.restore iniSz iniPos iniBytes)
          else
            bindPeek ctx s2 fun sep? s2 =>
              if tokIsWord sep? (s% "from") then
                let s3 := (tokenFn ctx s2).popSyntax
                let s4 := withPrecFn 0 termRec ctx s3
                if s4.hasError then s4 else
                let valStx := s4.stxStack.back
                let tyStx := s4.stxStack.getD (iniSz + 1)
                let s4 := s4.shrinkStack iniSz
                s4.pushSyntax (Syntax.mkNodeListF SyntaxKindF.typeAscription
                  [Syntax.mkSimpleAtomF (s% "("), valStx, Syntax.mkSimpleAtomF (s% ":"),
                   Syntax.mkNodeF SyntaxKindF.valuePrefix .snil, tyStx, Syntax.mkSimpleAtomF (s% ")")])
              else if tokIsAtom sep? (s% "by") then
                let s3 := withPrecFn 0 termRec ctx s2
                if s3.hasError then s3 else
                let valStx := s3.stxStack.back
                let tyStx := s3.stxStack.getD (iniSz + 1)
                let s3 := s3.shrinkStack iniSz
                s3.pushSyntax (Syntax.mkNodeListF SyntaxKindF.typeAscription
                  [Syntax.mkSimpleAtomF (s% "("), valStx, Syntax.mkSimpleAtomF (s% ":"),
                   Syntax.mkNodeF SyntaxKindF.valuePrefix .snil, tyStx, Syntax.mkSimpleAtomF (s% ")")])
              else
                identFn ctx (s2.restore iniSz iniPos iniBytes)
        else if Sym.beq word (s% "nomatch") then
          let iniSz := s.stackSize
          let s1 := (tokenFn ctx s).popSyntax
          let s2 := sepBy1TermCommaFn termRec false ctx s1
          if s2.hasError then s2 else
          let discrs := s2.stxStack.back
          (s2.shrinkStack iniSz).pushSyntax (Syntax.mkNodeListF SyntaxKindF.matchTerm
            [Syntax.mkSimpleAtomF (s% "match"), discrs, Syntax.mkSimpleAtomF (s% "with"), Syntax.mkNullNodeF .snil])
        else if Sym.beq word (s% "nofun") then
          (tokenFn ctx s).bindState fun s =>
            let s := s.popSyntax
            s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
        else if Sym.beq word (s% "bif") then
          -- Lean 4 Bool-valued `bif b then t else e` (`Init/Data/Bool.lean`)
          let iniSz := s.stackSize
          let iniPos := s.pos
          let iniBytes := s.remBytes
          let s1 := (tokenFn ctx s).popSyntax
          let s2 := withPrecFn 0 termRec ctx s1
          if s2.hasError then identFn ctx (s2.restore iniSz iniPos iniBytes)
          else
            bindPeek ctx s2 fun th? s2 =>
              if tokIsAtom th? (s% "then") then
                let s3 := (tokenFn ctx s2).popSyntax
                let s4 := withPrecFn 0 termRec ctx s3
                if s4.hasError then s4 else
                let s5 := symbolFn (s% "else") ctx s4
                if s5.hasError then s5 else
                let s6 := withPrecFn 0 termRec ctx s5
                if s6.hasError then s6 else
                let eStx := s6.stxStack.back
                let tStx := s6.stxStack.getD (iniSz + 1)
                let cStx := s6.stxStack.getD iniSz
                let s6 := s6.shrinkStack iniSz
                s6.pushSyntax (Syntax.mkNodeListF SyntaxKindF.ifTerm
                  [Syntax.mkSimpleAtomF (s% "if"), Syntax.mkNullNodeF .snil, cStx,
                   Syntax.mkSimpleAtomF (s% "then"), tStx, Syntax.mkSimpleAtomF (s% "else"), eStx])
              else identFn ctx (s2.restore iniSz iniPos iniBytes)
        else if Sym.beq word (s% "do") then
          let iniSz := s.stackSize
          let s1 := (tokenFn ctx s).popSyntax
          let s2 := doBlockStep termRec 16 ctx s1
          if s2.hasError then s2 else
          let lastStx := s2.stxStack.back
          (s2.shrinkStack iniSz).pushSyntax lastStx
        else if Sym.beq word (s% "set_option") then
          -- Term-level `set_option ... in <term>`
          let iniSz := s.stackSize
          let iniPos := s.pos
          let iniBytes := s.remBytes
          let s1 := (tokenFn ctx s).popSyntax
          let rec skipToIn : Nat → ParserState → Option ParserState
            | 0, _ => none
            | k + 1, st =>
              let (tk?, st) := peekToken ctx st
              match tk? with
              | none => none
              | some tk =>
                if stxIsAtom tk (s% "in") then some (tokenFn ctx st).popSyntax
                else skipToIn k (tokenFn ctx st).popSyntax
          match skipToIn 32 s1 with
          | some sIn => withPrecFn 0 termRec ctx sIn
          | none => identFn ctx (s1.restore iniSz iniPos iniBytes)
        else if Sym.beq word (s% "haveI") then
          let iniSz := s.stackSize
          let iniPos := s.pos
          let iniBytes := s.remBytes
          let s1 := (tokenFn ctx s).popSyntax
          let sFake := s1.pushSyntax (Syntax.mkSimpleAtomF (s% "have"))
          -- Reuse `have` body parsing (after consuming `haveI`)
          bindPeek ctx sFake fun patTok? sFake =>
            let sAfterId :=
              if tokIsAtom patTok? (s% ":") || tokIsAtom patTok? (s% ":=") then
                sFake.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
              else binderIdentFn ctx sFake
            let sRes :=
              sAfterId.bindState fun st =>
                if st.hasError then st else
                (optionalFn (seqFn (symbolFn (s% ":")) (withPrecFn 0 termRec)) ctx st).bindState fun st =>
                  if st.hasError then st else
                  (symbolFn (s% ":=") ctx st).bindState fun st =>
                    if st.hasError then st else
                    (withPrecFn 0 termRec ctx st).bindState fun st =>
                      if st.hasError then st else
                      (optionalFn (orelseFn (symbolFn (s% ";")) (symbolFn (s% "in"))) ctx st).bindState fun st =>
                      (withPrecFn 0 termRec ctx st).bindState fun st =>
                        st.mkNode SyntaxKindF.haveTerm iniSz
            if sRes.hasError then identFn ctx (sRes.restore iniSz iniPos iniBytes) else sRes
        else if Sym.beq word (s% "letI") then
          let iniSz := s.stackSize
          let iniPos := s.pos
          let iniBytes := s.remBytes
          let s1 := (tokenFn ctx s).popSyntax
          let sFake := (s1.pushSyntax (Syntax.mkSimpleAtomF (s% "let"))).pushSyntax (Syntax.mkNodeF SyntaxKindF.binderPrefix .snil)
          let sRes :=
            bindPeek ctx sFake fun patTok? sFake =>
              let sAfterId :=
                if tokIsAtom patTok? (s% ":") || tokIsAtom patTok? (s% ":=") then
                  sFake.pushSyntax (Syntax.mkSimpleIdentF (FName.simple (s% "this")))
                else binderIdentFn ctx sFake
              sAfterId.bindState fun st =>
                if st.hasError then st else
                (manySimpleOrBracketedBinderFn termRec ctx st).bindState fun st =>
                (optionalFn (fun c st2 =>
                  (symbolFn (s% ":") c st2).bindState fun st2 =>
                    if st2.hasError then st2 else
                    (valuePrefixFn c st2).bindState fun st2 =>
                      withPrecFn 0 termRec c st2) ctx st).bindState fun st =>
                  if st.hasError then st else
                  (symbolFn (s% ":=") ctx st).bindState fun st =>
                    if st.hasError then st else
                    (withPrecFn 0 termRec ctx st).bindState fun st =>
                      if st.hasError then st else
                      (optionalFn (orelseFn (symbolFn (s% ";")) (symbolFn (s% "in"))) ctx st).bindState fun st =>
                      (withPrecFn 0 termRec ctx st).bindState fun st =>
                        st.mkNode SyntaxKindF.letTerm iniSz
          if sRes.hasError then identFn ctx (sRes.restore iniSz iniPos iniBytes) else sRes
        else
          let iniSz := s.stackSize
          (identFn ctx s).bindState fun s =>
            bindPeek ctx s fun nextTok? s =>
              if tokIsAtom (nextTok?) (s% ".{") then
                (optUnivArgsFn ctx s).bindState fun s =>
                  s.mkNode SyntaxKindF.explicitTerm iniSz
              else s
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
          -- Fast path for delimiters & prefix ops (`(`, `{`, `[`, `-`, `!`, `if`, `match`, `by`, `calc`, `|`)
          if Nat.beq b0 40 || Nat.beq b0 123 || Nat.beq b0 91 || Nat.beq b0 45 || Nat.beq b0 33 ||
             Nat.beq b0 105 || Nat.beq b0 109 || Nat.beq b0 98 || Nat.beq b0 99 || Nat.beq b0 124 then
            leadTermDelims termRec tacticFuel sym ctx s
          else if Nat.beq b0 84 && Sym.beq rest (s% "ype") then
            -- `Type*`, `Type _`, `Type u`, `Type 0`, `Type (u + 1)`, or plain `Type`!
            let iniSz := s.stackSize
            (symbolFn (s% "Type") ctx s).bindState fun s =>
              bindPeek ctx s fun nextTok? s =>
                let sAfterLvl := match nextTok? with
                  | some tok@(.atom _ v) =>
                    if (Sym.beq v (s% "*") && hasNoSpaceBefore s tok) || Sym.beq v (s% "_") then
                      (tokenFn ctx s).bindState fun s =>
                        let s := s.popSyntax
                        s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.nullKind
                          [Syntax.mkSimpleIdentF (FName.simple (s% "_"))])
                    else if Sym.beq v (s% "(") then
                      optionalFn (atomicFn (withPrecFn maxPrec (levelAtomFn levelFn))) ctx s
                    else s.pushSyntax (Syntax.mkNullNodeF .snil)
                  | some (.node _ k _) =>
                    if k == SyntaxKindF.numLit then
                      optionalFn (atomicFn (withPrecFn maxPrec (levelAtomFn levelFn))) ctx s
                    else s.pushSyntax (Syntax.mkNullNodeF .snil)
                  | some tok@(.ident ..) =>
                    if !hasLeadingNewline tok then
                      optionalFn (atomicFn (withPrecFn maxPrec (levelAtomFn levelFn))) ctx s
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
          else if Nat.beq b0 46 then -- `.ctor` / `.1` leading-dot syntax, ASCII `.` cdot placeholder, OR `..` / `...`!
            if Sym.isEmpty rest then
              if peekIsLeadingDotTerm ctx s then
                let iniSz := s.stackSize
                (symbolFn (s% ".") ctx s).bindState fun s =>
                  let dotTok := s.stxStack.back
                  let s := s.popSyntax
                  (orelseFn identFn numLitFn ctx s).bindState fun s =>
                    if s.hasError then s else
                    let fieldTok := s.stxStack.back
                    let s := s.popSyntax
                    -- Optional `.{u, v}` on `.ctor.{u}`
                    let s :=
                      bindPeek ctx s fun uTok? s =>
                        if tokIsAtom uTok? (s% ".{") then
                          let uSz := s.stackSize
                          (optUnivArgsFn ctx s).shrinkStack uSz
                        else s
                    let s := s.shrinkStack iniSz
                    s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.projTerm
                      [Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")], dotTok, fieldTok])
              else
                -- Lean 4 ASCII `.` centered-dot section placeholder (`(. → .)`, `(!. && .)`, `¬ . < .`)!
                (tokenFn ctx s).bindState fun s =>
                  let s := s.popSyntax
                  s.pushSyntax (Syntax.mkSimpleAtomF (s% "·"))
            else if Sym.beq rest (s% ".") || Sym.beq rest (s% "..") then
              let iniSz := s.stackSize
              (tokenFn ctx s).bindState fun s =>
                s.mkNode SyntaxKindF.holeTerm iniSz
            else leadTermDelims termRec tacticFuel sym ctx s
          else if Nat.beq b0 63 && Sym.isEmpty rest then -- `?_` or `?m` named hole
            let iniSz := s.stackSize
            (tokenFn ctx s).bindState fun s =>
              bindPeek ctx s fun nt? s =>
                let s1 := match nt? with
                  | some ntok =>
                    if hasNoSpaceBefore s ntok && (stxIsIdent ntok || stxIsAtom ntok (s% "_")) then
                      (tokenFn ctx s).popSyntax
                    else s
                  | none => s
                (s1.shrinkStack iniSz).pushSyntax
                  (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
          else if Nat.beq b0 102 then
            if Sym.beq rest (s% "un") then
              leadTermFun termRec ctx s
            else if Sym.beq rest (s% "orall") then
              leadTermQuantifier termRec false ctx s
            else
              leadTermDelims termRec tacticFuel sym ctx s
          else if Nat.beq b0 108 && Sym.beq rest (s% "et") then
            leadTermLetHave termRec false ctx s
          else if Nat.beq b0 104 && Sym.beq rest (s% "ave") then
            leadTermLetHave termRec true ctx s
          else if Nat.beq b0 64 then
            if Sym.isEmpty rest then
              let iniSz := s.stackSize
              (symbolFn (s% "@") ctx s).bindState fun s =>
                bindPeek ctx s fun nt? s =>
                  if tokIsAtom nt? (s% "⟨") || tokIsAtom nt? (s% "(") then
                    let s := s.popSyntax
                    withPrecFn argPrec termRec ctx s
                  else
                    (identFn ctx s).bindState fun s =>
                    (optUnivArgsFn ctx s).bindState fun s =>
                      s.mkNode SyntaxKindF.explicitTerm iniSz
            else if Sym.beq rest (s% "&") then
              -- `@&ρ` borrowed parameter type annotation in Lean 4 `Init`
              (tokenFn ctx s).bindState fun s =>
                withPrecFn argPrec termRec ctx s.popSyntax
            else leadTermDelims termRec tacticFuel sym ctx s
          else if Nat.beq b0 83 && Sym.beq rest (s% "ort") then
            -- `Sort*`, `Sort _`, `Sort u`, `Sort 0`, `Sort (u + 1)`, or plain `Sort`!
            let iniSz := s.stackSize
            (symbolFn (s% "Sort") ctx s).bindState fun s =>
              bindPeek ctx s fun nextTok? s =>
                let sAfterLvl := match nextTok? with
                  | some tok@(.atom _ v) =>
                    if (Sym.beq v (s% "*") && hasNoSpaceBefore s tok) || Sym.beq v (s% "_") then
                      (tokenFn ctx s).bindState fun s =>
                        let s := s.popSyntax
                        s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.nullKind
                          [Syntax.mkSimpleIdentF (FName.simple (s% "_"))])
                    else if Sym.beq v (s% "(") then
                      optionalFn (atomicFn (withPrecFn maxPrec (levelAtomFn levelFn))) ctx s
                    else s.pushSyntax (Syntax.mkNullNodeF .snil)
                  | some (.node _ k _) =>
                    if k == SyntaxKindF.numLit then
                      optionalFn (atomicFn (withPrecFn maxPrec (levelAtomFn levelFn))) ctx s
                    else s.pushSyntax (Syntax.mkNullNodeF .snil)
                  | some tok@(.ident ..) =>
                    if !hasLeadingNewline tok then
                      optionalFn (atomicFn (withPrecFn maxPrec (levelAtomFn levelFn))) ctx s
                    else s.pushSyntax (Syntax.mkNullNodeF .snil)
                  | _ => s.pushSyntax (Syntax.mkNullNodeF .snil)
                sAfterLvl.bindState fun s =>
                  s.mkNode SyntaxKindF.sortTerm iniSz
          else if Nat.beq b0 111 && Sym.beq rest (s% "pen") then
            -- Term-level `open [scoped] Ns ... in <term>` (`Mathlib/Basic/Logic/Basic.lean:394`)!
            let s1 := (tokenFn ctx s).popSyntax
            let rec skipOpenToIn : Nat → ParserState → ParserState
              | 0, st => st.mkUnexpectedError (s% "expected 'in' after term-level 'open'")
              | k + 1, st =>
                bindPeek ctx st fun tk? st =>
                  match tk? with
                  | none => st.mkUnexpectedError (s% "expected 'in' after term-level 'open'")
                  | some tk =>
                    if stxIsAtom tk (s% "in") then (tokenFn ctx st).popSyntax
                    else skipOpenToIn k (tokenFn ctx st).popSyntax
            let sIn := skipOpenToIn 64 s1
            if sIn.hasError then sIn else withPrecFn 0 termRec ctx sIn
          else if Nat.beq b0 115 && Sym.beq rest (s% "orry") then
            let iniSz := s.stackSize
            (symbolFn (s% "sorry") ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.sorryTerm iniSz
          else if (Nat.beq b0 36 && Sym.isEmpty rest) || (Nat.beq b0 96 && (Sym.isEmpty rest || Sym.beq rest (s% "("))) then
            leadTermQuote termRec tacticFuel sym ctx s
          else if Nat.beq b0 194 && (match rest with | .cons b1 .nil => Nat.beq b1 183 | _ => false) then
            tokenFn ctx s
          else if Nat.beq b0 206 && (match rest with | .cons b1 .nil => Nat.beq b1 187 | _ => false) then
            leadTermFun termRec ctx s
          else if Sym.beq sym (s% "∀") || Sym.beq sym (s% "∃") || Sym.beq sym (s% "Π") then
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

/-- Helper: consume an optional `[param1, ...]` or `⁅param1, ...⁆` bracket after a parameterized
    Mathlib operator (`→ₗ[R]`, `→ₗ⁅R⁆`, `→ₐ[R]`, `→ₚ[R]`, `→L[𝕜]`, `→SL[σ]`, `≃ₗ[R]`, `≃ₗ⁅R⁆`, `⊗[R]`, `→[R]`, etc.). -/
def skipOptOpBracketParam (termRec : ParserFn) (requireNoSpace : Bool)
    (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun nt? s =>
    match nt? with
    | some ntok =>
      if (stxIsAtom ntok (s% "[") || stxIsAtom ntok (s% "⁅")) &&
         (!requireNoSpace || hasNoSpaceBefore s ntok) then
        let closeSym := if stxIsAtom ntok (s% "⁅") then s% "⁆" else s% "]"
        let bSz := s.stackSize
        let s1 := (tokenFn ctx s).popSyntax
        let s2 := sepBy1TermCommaFn termRec true ctx s1
        if s2.hasError then s2 else
        let s3 := symbolFn closeSym ctx s2
        if s3.hasError then s3 else s3.shrinkStack bSz
      else s
    | none => s

/-- Peek whether `[` is immediately followed by `×` (Mathlib continuous multilinear map `F [×n]→L[𝕜] G`). -/
def peekIsBracketCrossArrow (ctx : IxParserContext) (s : ParserState) : Bool :=
  let (t1?, s1) := peekToken ctx s
  if tokIsAtom t1? (s% "[") then
    let s2 := tokenFn ctx s1
    if s2.hasError then false
    else
      let (t2?, _) := peekToken ctx s2
      tokIsAtom t2? (s% "×")
  else false

/-- Peek whether `^` is immediately followed (zero space) by `[` (Mathlib iterate `f^[n]`). -/
def peekIsIteratePow (ctx : IxParserContext) (s : ParserState) : Bool :=
  let (t1?, s1) := peekToken ctx s
  if tokIsAtom t1? (s% "^") then
    let s2 := tokenFn ctx s1
    if s2.hasError then false
    else
      let (t2?, _) := peekToken ctx s2
      match t2? with
      | some tk => stxIsAtom tk (s% "[") && hasNoSpaceBefore s2 tk
      | none => false
  else false

/-- Cold helper for `trailingTermLoop`: dispatch `.field` projection, `a[i]` indexing,
    `f^[n]` iterate, `F [×n]→L[𝕜] G` multilinear arrows, `n#w` BitVec literals,
    `→`/`->` arrow (incl. `→[R]`), `<|` / `|>` pipelines, binary infix operators
    (incl. parameterized `→ₗ[R]`, `→ₗ⁅R⁆`, `≃ₗ[R]`, `⊗[R]`), and postfix operators.
    Returns `some s'` if an operator matched, or `none` to fall through to juxtaposition. -/
def trailAtomOpStep (termRec : ParserFn) (sym : Sym)
    (ctx : IxParserContext) (s : ParserState) : Option ParserState :=
  let (curTok?, s) := peekToken ctx s
  let noSpace := match curTok? with | some t => hasNoSpaceBefore s t | none => false
  -- 1. Field or index projection `.field` / `.0` (tightest binding, `maxPrec`, ONLY when no whitespace before `.`,
  --    so `f .ctor` falls through cleanly to juxtaposition application!)
  if Sym.beq sym (s% ".") && noSpace && Nat.ble (ctx.prec + 1) maxPrec then
    let iniSz := s.stackSize
    let s := symbolFn (s% ".") ctx s
    let s := orelseFn identFn numLitFn ctx s
    if s.hasError then some s
    else
      -- Optional `.{u, v}` universe levels on projected method `x.foo.{u}`
      let s :=
        bindPeek ctx s fun uTok? s =>
          if tokIsAtom uTok? (s% ".{") then
            let uSz := s.stackSize
            (optUnivArgsFn ctx s).shrinkStack uSz
          else s
      some (s.mkTrailingNode SyntaxKindF.projTerm iniSz maxPrec)
  -- 1a. Mathlib continuous multilinear map `F [×n]→L[𝕜] G` / `F [×n]→ₗ[R] G`
  else if Sym.beq sym (s% "[") && Nat.ble ctx.prec arrowPrec && peekIsBracketCrossArrow ctx s then
    let iniSz := s.stackSize
    let s := (tokenFn ctx s).popSyntax -- `[`
    let s := (tokenFn ctx s).popSyntax -- `×`
    let s := withPrecFn 0 termRec ctx s
    if s.hasError then some s else
    let s := s.popSyntax
    let s := symbolFn (s% "]") ctx s
    if s.hasError then some s else
    let s := s.popSyntax
    -- Consume arrow (`→L`, `→ₗ`, `→SL`, `→`, etc.) + optional `[𝕜]` param + RHS
    let (arrTok?, s) := peekToken ctx s
    let s := (tokenFn ctx s).popSyntax
    let s := match arrTok? with
      | some (.atom _ asym) => if isParameterizedMathlibOp asym then skipOptOpBracketParam termRec false ctx s else s
      | _ => s
    if s.hasError then some s else
    let s := withPrecFn arrowPrec termRec ctx s
    if s.hasError then some s else
    let rhsStx := s.stxStack.back
    let lhsStx := s.stxStack.getD (iniSz - 1)
    let s1 := s.shrinkStack (iniSz - 1)
    let app1 := Syntax.mkNodeListF SyntaxKindF.appTerm [Syntax.mkSimpleIdentF (fn% "ContinuousMultilinearMap"), lhsStx]
    some (s1.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm [app1, rhsStx]))
  -- 1b. Tight indexing `a[i]`, `a[i]!`, `a[i]?`, `a[i]'h`, `a[i:]`, `a[:j]`, `μ[f | m]` (ONLY when zero space before `[`!)
  else if Sym.beq sym (s% "[") && noSpace && Nat.ble (ctx.prec + 1) maxPrec then
    let iniSz := s.stackSize
    let s := (tokenFn ctx s).popSyntax
    -- Handle slice `a[:j]` (starts directly with `:`) OR normal `a[i...]`
    let (idxStx, s) := bindPeek ctx s fun ft? s =>
      if tokIsAtom ft? (s% ":") then
        (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")], s)
      else
        let s1 := withPrecFn 0 termRec ctx s
        if s1.hasError then (.missing, s1)
        else (s1.stxStack.back, s1.popSyntax)
    if s.hasError then some s else
    -- Optional `| m` (conditional expectation `μ[f | m]`) or `: [j]` (slice `a[i:j]` / `a[i:]`)
    let s :=
      bindPeek ctx s fun sep? s =>
        if tokIsAtom sep? (s% "|") || tokIsAtom sep? (s% ":") then
          let xSz := s.stackSize
          let s1 := (tokenFn ctx s).popSyntax
          bindPeek ctx s1 fun afterSep? s1 =>
            if tokIsAtom afterSep? (s% "]") then s1.shrinkStack xSz
            else
              let s2 := withPrecFn 0 termRec ctx s1
              if s2.hasError then s2 else s2.shrinkStack xSz
        else s
    if s.hasError then some s else
    let s := symbolFn (s% "]") ctx s
    if s.hasError then some s else
    let s := s.popSyntax
    -- Optional trailing `!`, `?`, or `'h` proof argument (no space)
    let s :=
      bindPeek ctx s fun suf? s =>
        match suf? with
        | some stok =>
          if hasNoSpaceBefore s stok then
            if stxIsAtom stok (s% "!") || stxIsAtom stok (s% "?") then
              (tokenFn ctx s).popSyntax
            else if stxIsAtom stok (s% "'") then
              let pSz := s.stackSize
              let s1 := (tokenFn ctx s).popSyntax
              let s2 := withPrecFn argPrec termRec ctx s1
              if s2.hasError then s2 else s2.shrinkStack pSz
            else s
          else s
        | none => s
    if s.hasError then some s else
    let lhsStx := s.stxStack.getD (iniSz - 1)
    let s1 := s.shrinkStack (iniSz - 1)
    let app1 := Syntax.mkNodeListF SyntaxKindF.appTerm [Syntax.mkSimpleIdentF (fn% "GetElem.getElem"), lhsStx]
    let app2 := Syntax.mkNodeListF SyntaxKindF.appTerm [app1, idxStx]
    some (s1.pushSyntax app2)
  -- 1b'. Mathlib function iterate `f^[n]` (`^` followed with zero space by `[`)!
  else if Sym.beq sym (s% "^") && Nat.ble (ctx.prec + 1) maxPrec && peekIsIteratePow ctx s then
    let iniSz := s.stackSize
    let s := (tokenFn ctx s).popSyntax -- `^`
    let s := (tokenFn ctx s).popSyntax -- `[`
    let s := withPrecFn 0 termRec ctx s
    if s.hasError then some s else
    let nStx := s.stxStack.back
    let s := s.popSyntax
    let s := symbolFn (s% "]") ctx s
    if s.hasError then some s else
    let s := s.popSyntax
    let lhsStx := s.stxStack.getD (iniSz - 1)
    let s1 := s.shrinkStack (iniSz - 1)
    let app1 := Syntax.mkNodeListF SyntaxKindF.appTerm [Syntax.mkSimpleIdentF (fn% "Nat.iterate"), lhsStx]
    some (s1.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm [app1, nStx]))
  -- 1c. BitVec literal `n#w` / `-1#_` (ONLY when zero space before `#`!)
  else if Sym.beq sym (s% "#") && noSpace && Nat.ble (ctx.prec + 1) maxPrec then
    let iniSz := s.stackSize
    let s := (tokenFn ctx s).popSyntax
    let s := withPrecFn maxPrec termRec ctx s
    if s.hasError then some s else
    let wStx := s.stxStack.back
    let lhsStx := s.stxStack.getD (iniSz - 1)
    let s1 := s.shrinkStack (iniSz - 1)
    let app1 := Syntax.mkNodeListF SyntaxKindF.appTerm [Syntax.mkSimpleIdentF (fn% "BitVec.ofNat"), wStx]
    let app2 := Syntax.mkNodeListF SyntaxKindF.appTerm [app1, lhsStx]
    some (s1.pushSyntax app2)
  -- 2. Non-dependent function arrow `A → @[unique] B` / `A -> @[borrowed] B` / `A →[R] B`
  else if (Sym.beq sym (s% "→") || Sym.beq sym (s% "->")) && Nat.ble ctx.prec arrowPrec then
    let iniSz := s.stackSize
    let s := tokenFn ctx s
    let s :=
      if Sym.beq sym (s% "→") then skipOptOpBracketParam termRec true ctx s else s
    if s.hasError then some s else
    let s := valuePrefixFn ctx s
    if s.hasError then some s else
    let s := withPrecFn arrowPrec termRec ctx s
    if s.hasError then some s
    else some (s.mkTrailingNode SyntaxKindF.arrowTerm iniSz arrowPrec)
  -- 2b. Pipeline `<|` (`f <| x` => `f x`) and `|>` (`x |> f` => `f x`, `x |>.field` => `x.field`)
  else if Sym.beq sym (s% "<|") && Nat.ble ctx.prec 10 then
    let iniSz := s.stackSize
    let s := (tokenFn ctx s).popSyntax
    let s := withPrecFn 10 termRec ctx s
    if s.hasError then some s else
    let rhsStx := s.stxStack.back
    let lhsStx := s.stxStack.getD (iniSz - 1)
    let s1 := s.shrinkStack (iniSz - 1)
    some (s1.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm [lhsStx, rhsStx]))
  else if Sym.beq sym (s% "|>") && Nat.ble ctx.prec 10 then
    let iniSz := s.stackSize
    let s := (tokenFn ctx s).popSyntax
    if peekIsLeadingDotTerm ctx s then
      let s := symbolFn (s% ".") ctx s
      let s := orelseFn identFn numLitFn ctx s
      if s.hasError then some s else
      some (s.mkTrailingNode SyntaxKindF.projTerm iniSz 10)
    else
      let s := withPrecFn 11 termRec ctx s
      if s.hasError then some s else
      let rhsStx := s.stxStack.back
      let lhsStx := s.stxStack.getD (iniSz - 1)
      let s1 := s.shrinkStack (iniSz - 1)
      some (s1.pushSyntax (Syntax.mkNodeListF SyntaxKindF.appTerm [rhsStx, lhsStx]))
  -- 3. Registered binary infix operator (including parameterized Mathlib ops `→ₗ[R]`, `≃ₗ[R]`, `⊗[R]`)
  else
    match findInfixOp? ctx.env sym ctx.prec with
    | some op =>
      let iniSz := s.stackSize
      let s := tokenFn ctx s
      let s :=
        if isParameterizedMathlibOp sym then
          let reqNoSp := Sym.beq sym (s% "⊗") || Sym.beq sym (s% "≃") || Sym.beq sym (s% "→*") || Sym.beq sym (s% "→+")
          skipOptOpBracketParam termRec reqNoSp ctx s
        else s
      if s.hasError then some s else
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

/-- Check whether a newline-preceded token looks like a structure/where field declaration
    (`fieldName [binders*] :=` or `fieldName :`) OR a `calc` continuation line (`_ <relOp> ...`),
    which must NEVER be eaten as a multiline argument! -/
def looksLikeFieldDeclOnNewline (ctx : IxParserContext) (s : ParserState) : Bool :=
  let (t0?, s0) := peekToken ctx s
  match t0? with
  | some (.atom _ sym) =>
    if Sym.beq sym (s% "_") then
      -- `_` followed by an infix relation (`_ =`, `_ ≃`, `_ ≤`, `_ ↔`, etc.) is a `calc` step!
      let s1 := tokenFn ctx s0
      if s1.hasError then false
      else
        let (t1?, _) := peekToken ctx s1
        match t1? with
        | some (.atom _ opSym) => (findInfixOp? ctx.env opSym 0).isSome
        | _ => false
    else false
  | some (.ident ..) =>
    let s1 := tokenFn ctx s0
    if s1.hasError then false
    else
      let rec scan : Nat → ParserState → Bool
        | 0, _ => false
        | k + 1, st =>
          let (tk?, st) := peekToken ctx st
          match tk? with
          | none => false
          | some tk =>
            if hasLeadingNewline tk then false
            else if stxIsAtom tk (s% ":=") || stxIsAtom tk (s% ":") then true
            else if stxIsIdent tk || stxIsAtom tk (s% "_") then
              scan k (tokenFn ctx st)
            else false
      scan 4 s1
  | _ => false

/-- Pratt trailing loop: handles `.field` / `.0` projections, `a[i]` indexing, function application `f a`
    (including `f .ctor` and Lean 4 off-side multiline application when `tokCol > lhsLineIndent`!),
    substructural function arrows `A → !B`, and binary infix / postfix operators. -/
def trailingTermLoop (termRec : ParserFn) (lhsLineIndent : Nat) (allowNlApp : Bool)
    (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    if s.hasError then s else
    let (tok?, s) := peekToken ctx s
    match tok? with
    | none => s
    | some tok =>
      -- If inside `‖ ... ‖` or `| ... |` and next token is the closing `‖`/`|`, stop immediately!
      if (ctx.inNorm && stxIsAtom tok (s% "‖")) || (ctx.inAbs && stxIsAtom tok (s% "|")) then s
      else
      let trailNotationHit? : Option ParserState :=
        match ctx.env.notations with
        | [] => none
        | nots => trailNotationStep termRec tok nots ctx s
      match trailNotationHit? with
      | some sHit => trailingTermLoop termRec lhsLineIndent allowNlApp ctx sHit fuel
      | none =>
        let nlOk :=
          if !hasLeadingNewline tok then true
          else allowNlApp && Nat.blt lhsLineIndent (peekedTokCol s) && !looksLikeFieldDeclOnNewline ctx s
        match tok with
        | .atom _ sym =>
          match trailAtomOpStep termRec sym ctx s with
          | some sNext => trailingTermLoop termRec lhsLineIndent allowNlApp ctx sNext fuel
          | none =>
            -- 4. Juxtaposition application `f arg` when `ctx.prec < argPrec` (same-line OR off-side indented!),
            --    including leading-dot `f .ctor`!
            let canArg :=
              if Sym.beq sym (s% ".") then !hasNoSpaceBefore s tok && peekIsLeadingDotTerm ctx s
              else if Sym.beq sym (s% "|") then
                -- Allow `f |x|` absolute value arg ONLY when `|` is immediately followed (zero space) by a term token,
                -- so `{ x | P }` and `| p1 | p2 =>` are NEVER affected!
                if ctx.inAbs || hasLeadingNewline tok then false
                else
                  let s1 := tokenFn ctx s
                  let (t2?, _) := peekToken ctx s1
                  match t2? with
                  | some tk2 => hasNoSpaceBefore s1 tk2
                  | none => false
              else canStartArg ctx.env tok
            if Nat.ble (ctx.prec + 1) argPrec && nlOk && canArg then
              let iniSz := s.stackSize
              let s := withPrecFn argPrec termRec ctx s
              if s.hasError then s else
              let s := s.mkTrailingNode SyntaxKindF.appTerm iniSz argPrec
              trailingTermLoop termRec lhsLineIndent allowNlApp ctx s fuel
            else
              s
        | _ =>
          -- Non-atom token (`.ident` or literal `.node`): skip operator lookups and check juxtaposition directly
          if Nat.ble (ctx.prec + 1) argPrec && nlOk && canStartArg ctx.env tok then
            let iniSz := s.stackSize
            let s := withPrecFn argPrec termRec ctx s
            if s.hasError then s else
            let s := s.mkTrailingNode SyntaxKindF.appTerm iniSz argPrec
            trailingTermLoop termRec lhsLineIndent allowNlApp ctx s fuel
          else
            s

/-- Parse an expression at minimum precedence `ctx.prec`, structurally recursive on `fuel : Nat`. -/
def termStep : Nat → ParserFn
  | 0 => fun _ s => s.mkUnexpectedError (s% "parser fuel exhausted in term")
  | fuel + 1 => fun ctx s =>
    let termRec := termStep fuel
    -- Record the effective enclosing line indentation in O(1) for Lean 4 multiline app:
    -- `min s.currLineIndent (peekedTokCol s)` preserves owner indentation (`lemma`/`have`/`def`)
    -- when indented deeper AND tracks dedentation cleanly!
    let (firstTok?, s) := peekToken ctx s
    let lhsLineIndent := match firstTok? with
      | some ft =>
        if hasLeadingNewline ft then Nat.min s.currLineIndent (peekedTokCol s)
        else s.currLineIndent
      | none => s.currLineIndent
    let s := leadTermFn termRec fuel ctx s
    if s.hasError then s else
    -- Never apply a trailing multiline argument to a `by ...` tactic block!
    let allowNlApp := !Syntax.isOfKindF s.stxStack.back SyntaxKindF.byTactic
    trailingTermLoop termRec lhsLineIndent allowNlApp ctx s parseFuel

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

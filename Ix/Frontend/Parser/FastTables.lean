/-
  Ix.Frontend.Parser.FastTables: O(1) first-byte-dispatched lookup tables for the
  default Ix lexer tokens, reserved keywords, infix operators, and arg-start atoms.

  Eliminates runtime `Trie.ofSymbols` / `ofKeywordsLoop` construction (~3,500+
  startup rows per invocation) and linear 28-67× `Sym.beq` scans per token while
  preserving 100% bit-exact maximal-munch and precedence semantics!
-/
module

public import Ix.Frontend.Parser.Types
public import Ix.Frontend.Parser.NotationTable

@[expose] public section

namespace Ix.Frontend.Parser

/-! ## 1. O(1) First-Byte-Dispatched Default Keyword Table (45 Reserved Keywords) -/

/-- Cold helper: check keywords starting with `a..i` (bytes 97..105). -/
def isDefaultKeywordAI (b0 : Nat) (rest : Sym) : Bool :=
  if Nat.beq b0 97 then -- 'a': abbrev, axiom
    Sym.beq rest (s% "bbrev") || Sym.beq rest (s% "xiom")
  else if Nat.beq b0 98 then -- 'b': by
    Sym.beq rest (s% "y")
  else if Nat.beq b0 99 then -- 'c': calc, class
    Sym.beq rest (s% "alc") || Sym.beq rest (s% "lass")
  else if Nat.beq b0 100 then -- 'd': def, deriving
    Sym.beq rest (s% "ef") || Sym.beq rest (s% "eriving")
  else if Nat.beq b0 101 then -- 'e': else, end, export, extending, extends
    Sym.beq rest (s% "lse") || Sym.beq rest (s% "nd") ||
    Sym.beq rest (s% "xport") || Sym.beq rest (s% "xtends") || Sym.beq rest (s% "xtending")
  else if Nat.beq b0 102 then -- 'f': forall, fun
    Sym.beq rest (s% "un") || Sym.beq rest (s% "orall")
  else if Nat.beq b0 104 then -- 'h': have
    Sym.beq rest (s% "ave")
  else if Nat.beq b0 105 then -- 'i': if, import, in, inductive, instance
    Sym.beq rest (s% "f") || Sym.beq rest (s% "n") ||
    Sym.beq rest (s% "mport") || Sym.beq rest (s% "nductive") || Sym.beq rest (s% "nstance")
  else
    false

/-- Cold helper: check keywords starting with `l..w` (bytes 108..119). -/
def isDefaultKeywordLW (b0 : Nat) (rest : Sym) : Bool :=
  if Nat.beq b0 108 then -- 'l': lemma, let
    Sym.beq rest (s% "et") || Sym.beq rest (s% "emma")
  else if Nat.beq b0 109 then -- 'm': match, mutual
    Sym.beq rest (s% "atch") || Sym.beq rest (s% "utual")
  else if Nat.beq b0 110 then -- 'n': namespace, noncomputable
    Sym.beq rest (s% "amespace") || Sym.beq rest (s% "oncomputable")
  else if Nat.beq b0 111 then -- 'o': opaque, open
    Sym.beq rest (s% "pen") || Sym.beq rest (s% "paque")
  else if Nat.beq b0 112 then -- 'p': partial, private, protected
    Sym.beq rest (s% "rivate") || Sym.beq rest (s% "rotected") || Sym.beq rest (s% "artial")
  else if Nat.beq b0 115 then -- 's': section, sorry, structure
    Sym.beq rest (s% "tructure") || Sym.beq rest (s% "ection") || Sym.beq rest (s% "orry")
  else if Nat.beq b0 116 then -- 't': then, theorem
    Sym.beq rest (s% "hen") || Sym.beq rest (s% "heorem")
  else if Nat.beq b0 117 then -- 'u': universe, unsafe
    Sym.beq rest (s% "niverse") || Sym.beq rest (s% "nsafe")
  else if Nat.beq b0 118 then -- 'v': variable
    Sym.beq rest (s% "ariable")
  else if Nat.beq b0 119 then -- 'w': where, with
    Sym.beq rest (s% "here") || Sym.beq rest (s% "ith")
  else
    false

/-- O(1) first-byte-dispatched reserved keyword check matching `defaultKeywords` exactly. -/
def isDefaultKeyword : Sym → Bool
  | .nil => false
  | .cons b0 rest =>
    if Nat.ble 97 b0 && Nat.ble b0 105 then
      isDefaultKeywordAI b0 rest
    else if Nat.ble 108 b0 && Nat.ble b0 119 then
      isDefaultKeywordLW b0 rest
    else if Nat.beq b0 80 then -- 'P': Prop
      Sym.beq rest (s% "rop")
    else if Nat.beq b0 83 then -- 'S': Sort
      Sym.beq rest (s% "ort")
    else if Nat.beq b0 84 then -- 'T': Type
      Sym.beq rest (s% "ype")
    else if Nat.beq b0 95 then -- '_': _
      Sym.isEmpty rest
    else
      false

/-! ## 2. O(1) First-Byte-Dispatched Default Token Scanner (64 Maximal-Munch Symbols) -/

/-- Cold helper: maximal-munch match of multi-byte UTF-8 default & Mathlib tokens. -/
def matchDefaultUtf8TokenBytes (pos : Nat) (b0 : Nat) (rest0 : Sym) : Option (Sym × Nat × Sym) :=
  matchMathlibUtf8TokenBytes pos b0 rest0

/-- Cold helper: maximal-munch match of less-common ASCII operator/punctuation tokens. -/
def matchDefaultAsciiOpBytes (pos : Nat) (b0 : Nat) (rest0 : Sym) : Option (Sym × Nat × Sym) :=
  if Nat.beq b0 60 then -- '<': <|>, <$>, <*>, <<<, <=>, <==, <->, <;>, <=, <|, <-, <$, <*, <<, <ᶠ, <
    match rest0 with
    | .cons b1 rest1 =>
      if Nat.beq b1 61 then -- <=, <=>, <==, <=<
        match rest1 with
        | .cons 62 rest2 => some (s% "<=>", Nat.add pos 3, rest2)
        | .cons 61 rest2 => some (s% "<==", Nat.add pos 3, rest2)
        | .cons 60 rest2 => some (s% "<=<", Nat.add pos 3, rest2)
        | _ => some (s% "<=", Nat.add pos 2, rest1)
      else if Nat.beq b1 124 then -- <|>, <|
        match rest1 with
        | .cons 62 rest2 => some (s% "<|>", Nat.add pos 3, rest2)
        | _ => some (s% "<|", Nat.add pos 2, rest1)
      else if Nat.beq b1 36 then -- <$>, <$
        match rest1 with
        | .cons 62 rest2 => some (s% "<$>", Nat.add pos 3, rest2)
        | _ => some (s% "<$", Nat.add pos 2, rest1)
      else if Nat.beq b1 42 then -- <*>, <*
        match rest1 with
        | .cons 62 rest2 => some (s% "<*>", Nat.add pos 3, rest2)
        | _ => some (s% "<*", Nat.add pos 2, rest1)
      else if Nat.beq b1 60 then -- <<<, <<
        match rest1 with
        | .cons 60 rest2 => some (s% "<<<", Nat.add pos 3, rest2)
        | _ => some (s% "<<", Nat.add pos 2, rest1)
      else if Nat.beq b1 43 then -- <+~, <+:, <+
        match rest1 with
        | .cons 126 rest2 => some (s% "<+~", Nat.add pos 3, rest2)
        | .cons 58 rest2 => some (s% "<+:", Nat.add pos 3, rest2)
        | _ => some (s% "<+", Nat.add pos 2, rest1)
      else if Nat.beq b1 58 then -- <:+:, <:+
        match rest1 with
        | .cons 43 (.cons 58 rest3) => some (s% "<:+:", Nat.add pos 4, rest3)
        | .cons 43 rest2 => some (s% "<:+", Nat.add pos 3, rest2)
        | _ => some (s% "<", Nat.add pos 1, rest0)
      else if Nat.beq b1 45 then
        match rest1 with
        | .cons b2 rest2 =>
          if Nat.beq b2 62 then some (s% "<->", Nat.add pos 3, rest2)
          else some (s% "<-", Nat.add pos 2, rest1)
        | .nil => some (s% "<-", Nat.add pos 2, rest1)
      else if Nat.beq b1 59 then
        match rest1 with
        | .cons b2 rest2 =>
          if Nat.beq b2 62 then some (s% "<;>", Nat.add pos 3, rest2)
          else some (s% "<", Nat.add pos 1, rest0)
        | .nil => some (s% "<", Nat.add pos 1, rest0)
      else
        match matchSymPrefix (s% "•") rest0 with
        | some r => some (s% "<•", Nat.add pos 4, r)
        | none =>
          match matchSymPrefix (s% "ᶠ") rest0 with
          | some r => some (s% "<ᶠ", Nat.add pos 4, r)
          | none => some (s% "<", Nat.add pos 1, rest0)
    | .nil => some (s% "<", Nat.add pos 1, .nil)
  else if Nat.beq b0 62 then -- '>': >=>, >>=, >>>, >>, >=, >ᶠ, >
    match rest0 with
    | .cons b1 rest1 =>
      if Nat.beq b1 61 then
        match rest1 with
        | .cons 62 rest2 => some (s% ">=>", Nat.add pos 3, rest2)
        | _ => some (s% ">=", Nat.add pos 2, rest1)
      else if Nat.beq b1 62 then
        match rest1 with
        | .cons 61 rest2 => some (s% ">>=", Nat.add pos 3, rest2)
        | .cons 62 rest2 => some (s% ">>>", Nat.add pos 3, rest2)
        | _ => some (s% ">>", Nat.add pos 2, rest1)
      else
        match matchSymPrefix (s% "ᶠ") rest0 with
        | some r => some (s% ">ᶠ", Nat.add pos 4, r)
        | none => some (s% ">", Nat.add pos 1, rest0)
    | .nil => some (s% ">", Nat.add pos 1, .nil)
  else if Nat.beq b0 43 then -- '+': ++, +ᵥ, +
    match rest0 with
    | .cons 43 rest1 => some (s% "++", Nat.add pos 2, rest1)
    | _ =>
      match matchSymPrefix (s% "ᵥ") rest0 with
      | some r => some (s% "+ᵥ", Nat.add pos 4, r)
      | none => some (s% "+", Nat.add pos 1, rest0)
  else if Nat.beq b0 33 then -- '!': !![, !=, !
    match rest0 with
    | .cons 33 (.cons 91 rest2) => some (s% "!![", Nat.add pos 3, rest2)
    | .cons 61 rest1 => some (s% "!=", Nat.add pos 2, rest1)
    | _ => some (s% "!", Nat.add pos 1, rest0)
  else if Nat.beq b0 38 then -- '&': &&&, &&, &
    match rest0 with
    | .cons 38 rest1 =>
      match rest1 with
      | .cons 38 rest2 => some (s% "&&&", Nat.add pos 3, rest2)
      | _ => some (s% "&&", Nat.add pos 2, rest1)
    | _ => some (s% "&", Nat.add pos 1, rest0)
  else if Nat.beq b0 47 then -- '/': //, /\, /
    match rest0 with
    | .cons 47 rest1 => some (s% "//", Nat.add pos 2, rest1)
    | .cons 92 rest1 => some (s% "/\\", Nat.add pos 2, rest1)
    | _ => some (s% "/", Nat.add pos 1, rest0)
  else if Nat.beq b0 92 then -- '\': \/, \ (Set.diff)
    match rest0 with
    | .cons 47 rest1 => some (s% "\\/", Nat.add pos 2, rest1)
    | _ => some (s% "\\", Nat.add pos 1, rest0)
  else if Nat.beq b0 96 then -- '`': `(, `
    match rest0 with
    | .cons b1 rest1 =>
      if Nat.beq b1 40 then some (s% "`(", Nat.add pos 2, rest1)
      else some (s% "`", Nat.add pos 1, rest0)
    | .nil => some (s% "`", Nat.add pos 1, .nil)
  else if Nat.beq b0 42 then -- '*': *>, **, *
    match rest0 with
    | .cons 62 rest1 => some (s% "*>", Nat.add pos 2, rest1)
    | .cons 42 rest1 => some (s% "**", Nat.add pos 2, rest1)
    | _ => some (s% "*", Nat.add pos 1, rest0)
  else if Nat.beq b0 37 then some (s% "%", Nat.add pos 1, rest0)
  else if Nat.beq b0 94 then -- '^': ^^^, ^
    match rest0 with
    | .cons 94 (.cons 94 rest2) => some (s% "^^^", Nat.add pos 3, rest2)
    | _ => some (s% "^", Nat.add pos 1, rest0)
  else if Nat.beq b0 91 then some (s% "[", Nat.add pos 1, rest0)
  else if Nat.beq b0 93 then some (s% "]", Nat.add pos 1, rest0)
  else if Nat.beq b0 64 then -- '@': @[, @&, @
    match rest0 with
    | .cons 91 rest1 => some (s% "@[", Nat.add pos 2, rest1)
    | .cons 38 rest1 => some (s% "@&", Nat.add pos 2, rest1)
    | _ => some (s% "@", Nat.add pos 1, rest0)
  else if Nat.beq b0 35 then -- '#': #[, # (after exact 64/128-hex hashRef & #merge already tried)
    match rest0 with
    | .cons 91 rest1 => some (s% "#[", Nat.add pos 2, rest1)
    | _ => some (s% "#", Nat.add pos 1, rest0)
  else if Nat.beq b0 63 then some (s% "?", Nat.add pos 1, rest0)
  else if Nat.beq b0 36 then -- $>, $
    match rest0 with
    | .cons 62 rest1 => some (s% "$>", Nat.add pos 2, rest1)
    | _ => some (s% "$", Nat.add pos 1, rest0)
  else if Nat.beq b0 126 then -- '~': ~~~, ~>, ~
    match rest0 with
    | .cons 126 (.cons 126 rest2) => some (s% "~~~", Nat.add pos 3, rest2)
    | .cons 62 rest1 => some (s% "~>", Nat.add pos 2, rest1)
    | _ => some (s% "~", Nat.add pos 1, rest0)
  else if Nat.beq b0 39 then -- '' (Set.image) or single ' (for `a[i]'h` proof indexing)
    match rest0 with
    | .cons 39 rest1 => some (s% "''", Nat.add pos 2, rest1)
    | _ => some (s% "'", Nat.add pos 1, rest0)
  else if Nat.beq b0 95 then some (s% "_", Nat.add pos 1, rest0)
  else none

/-- Hot O(1) maximal-munch default token matcher (fast path for `(`, `)`, `:`, `:=`, `,`, `.`,
    `{`, `}`, `=`, `=>`, `-`, `->`, `|`, `;`, with cold helpers for ops & UTF-8).
    NOTE: `{` and `}` are ALWAYS lexed as single tokens (fixing the greedy `}}` bug on `.{u}}`);
    `{{ ... }}` strict-implicit binders are parsed contextually! -/
def matchDefaultTokenBytes (pos : Nat) : Sym → Option (Sym × Nat × Sym)
  | .nil => none
  | .cons b0 rest0 =>
    if Nat.beq b0 40 then some (s% "(", Nat.add pos 1, rest0)
    else if Nat.beq b0 41 then some (s% ")", Nat.add pos 1, rest0)
    else if Nat.beq b0 58 then -- ':': :=, ::, :
      match rest0 with
      | .cons b1 rest1 =>
        if Nat.beq b1 61 then some (s% ":=", Nat.add pos 2, rest1)
        else if Nat.beq b1 58 then some (s% "::", Nat.add pos 2, rest1)
        else some (s% ":", Nat.add pos 1, rest0)
      | .nil => some (s% ":", Nat.add pos 1, .nil)
    else if Nat.beq b0 44 then some (s% ",", Nat.add pos 1, rest0)
    else if Nat.beq b0 59 then some (s% ";", Nat.add pos 1, rest0)
    else if Nat.beq b0 46 then -- '.': ..., .., .{, .
      match rest0 with
      | .cons 46 rest1 =>
        match rest1 with
        | .cons 46 rest2 => some (s% "...", Nat.add pos 3, rest2)
        | _ => some (s% "..", Nat.add pos 2, rest1)
      | .cons 123 rest1 => some (s% ".{", Nat.add pos 2, rest1)
      | _ => some (s% ".", Nat.add pos 1, rest0)
    else if Nat.beq b0 123 then some (s% "{", Nat.add pos 1, rest0)
    else if Nat.beq b0 125 then some (s% "}", Nat.add pos 1, rest0)
    else if Nat.beq b0 61 then -- '=': ==>, =<<, =>, ==, =ᶠ, =ᵐ, =
      match rest0 with
      | .cons 61 rest1 =>
        match rest1 with
        | .cons 62 rest2 => some (s% "==>", Nat.add pos 3, rest2)
        | _ => some (s% "==", Nat.add pos 2, rest1)
      | .cons 60 (.cons 60 rest2) => some (s% "=<<", Nat.add pos 3, rest2)
      | .cons 62 rest1 => some (s% "=>", Nat.add pos 2, rest1)
      | _ =>
        match matchSymPrefix (s% "ᶠ") rest0 with
        | some r => some (s% "=ᶠ", Nat.add pos 4, r)
        | none =>
          match matchSymPrefix (s% "ᵐ") rest0 with
          | some r => some (s% "=ᵐ", Nat.add pos 4, r)
          | none => some (s% "=", Nat.add pos 1, rest0)
    else if Nat.beq b0 45 then -- '-': ->, -ᵥ, -
      match rest0 with
      | .cons 62 rest1 => some (s% "->", Nat.add pos 2, rest1)
      | _ =>
        match matchSymPrefix (s% "ᵥ") rest0 with
        | some r => some (s% "-ᵥ", Nat.add pos 4, r)
        | none => some (s% "-", Nat.add pos 1, rest0)
    else if Nat.beq b0 124 then -- '|': |||, ||, |>, |
      match rest0 with
      | .cons 124 rest1 =>
        match rest1 with
        | .cons 124 rest2 => some (s% "|||", Nat.add pos 3, rest2)
        | _ => some (s% "||", Nat.add pos 2, rest1)
      | .cons 62 rest1 => some (s% "|>", Nat.add pos 2, rest1)
      | _ => some (s% "|", Nat.add pos 1, rest0)
    else if Nat.ble 194 b0 then
      matchDefaultUtf8TokenBytes pos b0 rest0
    else
      matchDefaultAsciiOpBytes pos b0 rest0

/-! ## 3. O(1) First-Byte-Dispatched Default Infix Operator Table (28 Operators) -/

/-- Cold helper: look up one of the 28 builtin infix operators by first byte `b0` and tail `rest`.
    Returns `none` in 1-2 checks for all non-operators (`(`, `)`, `,`, `:`, `:=`, `=>`, letters, etc.). -/
def lookupDefaultInfixOpCore (b0 : Nat) (rest : Sym) : Option OperatorSpec :=
  if Nat.beq b0 43 then -- '+', '++'
    if Sym.isEmpty rest then
      some { symbol := s% "+", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 65, targetFn := some (FName.mkStr2 (s% "HAdd") (s% "hAdd")) }
    else if Sym.beq rest (s% "+") then
      some { symbol := s% "++", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 65, targetFn := some (FName.mkStr2 (s% "HAppend") (s% "hAppend")) }
    else none
  else if Nat.beq b0 45 then -- '-'
    if Sym.isEmpty rest then
      some { symbol := s% "-", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 65, targetFn := some (FName.mkStr2 (s% "HSub") (s% "hSub")) }
    else none
  else if Nat.beq b0 42 then -- '*'
    if Sym.isEmpty rest then
      some { symbol := s% "*", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 70, targetFn := some (FName.mkStr2 (s% "HMul") (s% "hMul")) }
    else none
  else if Nat.beq b0 61 then -- '=', '=='
    if Sym.isEmpty rest then
      some { symbol := s% "=", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.simple (s% "Eq")) }
    else if Sym.beq rest (s% "=") then
      some { symbol := s% "==", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "BEq") (s% "beq")) }
    else none
  else if Nat.beq b0 47 then -- '/', '/\'
    if Sym.isEmpty rest then
      some { symbol := s% "/", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 70, targetFn := some (FName.mkStr2 (s% "HDiv") (s% "hDiv")) }
    else if Sym.beq rest (s% "\\") then
      some { symbol := s% "/\\", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 35, targetFn := some (FName.simple (s% "And")) }
    else none
  else if Nat.beq b0 37 then -- '%'
    if Sym.isEmpty rest then
      some { symbol := s% "%", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 70, targetFn := some (FName.mkStr2 (s% "HMod") (s% "hMod")) }
    else none
  else if Nat.beq b0 94 then -- '^'
    if Sym.isEmpty rest then
      some { symbol := s% "^", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 80, targetFn := some (FName.mkStr2 (s% "HPow") (s% "hPow")) }
    else none
  else if Nat.beq b0 58 then -- '::'
    if Sym.beq rest (s% ":") then
      some { symbol := s% "::", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 67, targetFn := some (FName.mkStr2 (s% "List") (s% "cons")) }
    else none
  else if Nat.beq b0 33 then -- '!='
    if Sym.beq rest (s% "=") then
      some { symbol := s% "!=", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.simple (s% "bne")) }
    else none
  else if Nat.beq b0 60 then -- '<', '<=', '<->', '<|'
    if Sym.isEmpty rest then
      some { symbol := s% "<", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "LT") (s% "lt")) }
    else if Sym.beq rest (s% "=") then
      some { symbol := s% "<=", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "LE") (s% "le")) }
    else if Sym.beq rest (s% "->") then
      some { symbol := s% "<->", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 20, targetFn := some (FName.simple (s% "Iff")) }
    else if Sym.beq rest (s% "|") then
      some { symbol := s% "<|", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 10, targetFn := none }
    else none
  else if Nat.beq b0 62 then -- '>', '>='
    if Sym.isEmpty rest then
      some { symbol := s% ">", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "GT") (s% "gt")) }
    else if Sym.beq rest (s% "=") then
      some { symbol := s% ">=", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "GE") (s% "ge")) }
    else none
  else if Nat.beq b0 38 then -- '&&'
    if Sym.beq rest (s% "&") then
      some { symbol := s% "&&", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 35, targetFn := some (FName.simple (s% "and")) }
    else none
  else if Nat.beq b0 124 then -- '||', '|>'
    if Sym.beq rest (s% "|") then
      some { symbol := s% "||", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 30, targetFn := some (FName.simple (s% "or")) }
    else if Sym.beq rest (s% ">") then
      some { symbol := s% "|>", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 10, targetFn := none }
    else none
  else if Nat.beq b0 92 then -- '\/'
    if Sym.beq rest (s% "/") then
      some { symbol := s% "\\/", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 30, targetFn := some (FName.simple (s% "Or")) }
    else none
  else if Nat.beq b0 226 then -- UTF-8: ≠, ≤, ≥, ∧, ∨, ↔
    match rest with
    | .cons b1 (.cons b2 .nil) =>
      if Nat.beq b1 137 then
        if Nat.beq b2 160 then some { symbol := s% "≠", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.simple (s% "Ne")) }
        else if Nat.beq b2 164 then some { symbol := s% "≤", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "LE") (s% "le")) }
        else if Nat.beq b2 165 then some { symbol := s% "≥", kind := SyntaxKindF.binOpTerm, fixity := .infixn, prec := 50, targetFn := some (FName.mkStr2 (s% "GE") (s% "ge")) }
        else none
      else if Nat.beq b1 136 then
        if Nat.beq b2 167 then some { symbol := s% "∧", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 35, targetFn := some (FName.simple (s% "And")) }
        else if Nat.beq b2 168 then some { symbol := s% "∨", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 30, targetFn := some (FName.simple (s% "Or")) }
        else none
      else if Nat.beq b1 134 && Nat.beq b2 148 then
        some { symbol := s% "↔", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 20, targetFn := some (FName.simple (s% "Iff")) }
      else none
    | _ => none
  else
    none

/-- Fast O(1) default infix operator check (rejects common delimiters `)`, `(`, `,`, `;`, `.`
    and letters immediately without entering `lookupDefaultInfixOpCore`, and falls through
    to seeded Lean 4 + Mathlib Unicode/ASCII operators via `lookupMathlibInfixOp?`). -/
def lookupDefaultInfixOp? (sym : Sym) (minPrec : Nat) : Option OperatorSpec :=
  match sym with
  | .nil => none
  | .cons b0 rest =>
    -- Fast reject: letters (`A-Z`, `a-z`), `(`, `)`, `,`, `;`, `.`, `{`, `}`, `[`, `]`
    if Nat.beq b0 40 || Nat.beq b0 41 || Nat.beq b0 44 || Nat.beq b0 46 || Nat.beq b0 59 ||
       Nat.beq b0 123 || Nat.beq b0 125 || Nat.beq b0 91 || Nat.beq b0 93 ||
       (Nat.ble 65 b0 && Nat.ble b0 90) || (Nat.ble 97 b0 && Nat.ble b0 122) then
      none
    else
      match lookupDefaultInfixOpCore b0 rest with
      | some op => if Nat.ble minPrec op.prec then some op else none
      | none => lookupMathlibInfixOp? (.cons b0 rest) minPrec

/-- Fast O(1) check whether an `.atom` symbol can start a juxtaposition argument `f arg`
    under the default parser environment (including Lean 4 + Mathlib prefix/delimited/nullary atoms
    and `fun`/`λ` lambdas!). -/
def defaultCanStartArgAtom : Sym → Bool
  | .nil => false
  | .cons b0 rest =>
    -- Always-yes single-byte openers: '(', '[', '@', '_', '$', '`', '?', '#', '~'
    if Nat.beq b0 40 || Nat.beq b0 91 || Nat.beq b0 95 || Nat.beq b0 36 || Nat.beq b0 63 then
      Sym.isEmpty rest
    else if Nat.beq b0 64 then -- '@', '@&' (NOT '@[')
      Sym.isEmpty rest || Sym.beq rest (s% "&")
    else if Nat.beq b0 35 then -- '#[', '#'
      Sym.isEmpty rest || Sym.beq rest (s% "[")
    else if Nat.beq b0 96 then -- '`', '`('
      Sym.isEmpty rest || Sym.beq rest (s% "(")
    else if Nat.beq b0 126 then -- '~', '~~~' (NOT '~>')
      Sym.isEmpty rest || Sym.beq rest (s% "~~")
    else if Nat.beq b0 123 then true -- '{'
    else if Nat.beq b0 46 then -- '..' or '...' (single '.' handled contextually for `.ctor`!)
      Sym.beq rest (s% ".") || Sym.beq rest (s% "..")
    -- Always-no closers, separators, and binary ops: ')', '}', ']', ':', ';', ',', '|', '=', '-', '>', '<', '+', '*', '/', '%', '^', '\'
    else if Nat.beq b0 41 || Nat.beq b0 125 || Nat.beq b0 93 || Nat.beq b0 58 ||
            Nat.beq b0 59 || Nat.beq b0 44 || Nat.beq b0 124 || Nat.beq b0 61 ||
            Nat.beq b0 45 || Nat.beq b0 62 || Nat.beq b0 60 || Nat.beq b0 43 ||
            Nat.beq b0 42 || Nat.beq b0 47 || Nat.beq b0 37 || Nat.beq b0 94 ||
            Nat.beq b0 92 then
      false
    else if Nat.beq b0 80 then Sym.beq rest (s% "rop") -- Prop
    else if Nat.beq b0 84 then Sym.beq rest (s% "ype") -- Type
    else if Nat.beq b0 83 then Sym.beq rest (s% "ort") -- Sort
    else if Nat.beq b0 206 then -- 'λ', 'λ_', 'Π', 'Σ', 'Σ''
      Sym.beq rest (.cons 187 .nil) || Sym.beq rest (.cons 187 (.cons 95 .nil)) ||
      Sym.beq rest (.cons 160 .nil) ||
      Sym.beq rest (.cons 163 .nil) || Sym.beq rest (.cons 163 (.cons 39 .nil))
    else if Nat.beq b0 226 then
      let full := .cons b0 rest
      Sym.beq full (s% "⟨") || Sym.beq full (s% "⦃") || isMathlibArgStartAtom full
    else if Nat.beq b0 194 then
      let full := .cons b0 rest
      Sym.beq full (s% "·") || Sym.beq full (s% "±")
    else if Nat.beq b0 116 then -- 'true' yes, 'then'/'theorem' no
      Sym.beq rest (s% "rue")
    else if Nat.beq b0 102 then -- 'false' and 'fun' yes; 'from'/'forall' no
      Sym.beq rest (s% "alse") || Sym.beq rest (s% "un")
    else if Nat.beq b0 115 then -- 'sorry' yes
      Sym.beq rest (s% "orry")
    else if Nat.beq b0 33 then -- '!' and '!![' yes; '!=' no
      Sym.isEmpty rest || Sym.beq rest (s% "![")
    else
      !(isDefaultKeyword (.cons b0 rest) || (lookupDefaultInfixOp? (.cons b0 rest) 0).isSome)

end Ix.Frontend.Parser

/-
  Ix.Frontend.Parser.Basic: Pure, total UTF-8 byte lexer and parser combinators
  for the Ix Frontend.

  100% free of Lean `String` literals (`Lit.str`), `Char`, `UInt32`, and `Ix.Name`
  in the circuit execution path: scans `Sym` (`ByteList`) directly in $O(1)$ per byte!
-/
module

public import Ix.Frontend.Parser.Types
public import Ix.Frontend.Parser.FastTables

@[expose] public section

namespace Ix.Frontend.Parser

/-! ## Pure ASCII & UTF-8 Byte Predicates -/

@[inline] def isSpaceByte (b : Nat) : Bool :=
  Nat.beq b 32 || Nat.beq b 10 || Nat.beq b 9 || Nat.beq b 13

@[inline] def isDigitByte (b : Nat) : Bool :=
  Nat.ble 48 b && Nat.ble b 57

@[inline] def isHexDigitByte (b : Nat) : Bool :=
  (Nat.ble 48 b && Nat.ble b 57) ||
  (Nat.ble 97 b && Nat.ble b 102) ||
  (Nat.ble 65 b && Nat.ble b 70)

@[inline] def hexDigitValByte (b : Nat) : Nat :=
  if Nat.ble 48 b && Nat.ble b 57 then Nat.sub b 48
  else if Nat.ble 97 b && Nat.ble b 102 then Nat.sub b 87
  else if Nat.ble 65 b && Nat.ble b 70 then Nat.sub b 55
  else 0

@[inline] def isAsciiLetterByte (b : Nat) : Bool :=
  (Nat.ble 97 b && Nat.ble b 122) || (Nat.ble 65 b && Nat.ble b 90)

@[inline] def isAsciiIdFirstByte (b : Nat) : Bool :=
  isAsciiLetterByte b || Nat.beq b 95

@[inline] def isAsciiIdRestByte (b : Nat) : Bool :=
  isAsciiLetterByte b || isDigitByte b ||
  Nat.beq b 95 || Nat.beq b 39 || Nat.beq b 63 || Nat.beq b 33

/-- Cold helper: check if a non-ASCII UTF-8 byte sequence starts with a Lean 4.37 `isLetterLike`
    scalar (Latin-1/Ext-A excl. `×`/`÷`, Greek/Coptic excl. `λ`/`Π`/`Σ`, Polytonic Greek,
    Letterlike `U+2100..U+214F`, Math Alphanumeric `U+1D400..U+1D7FF`).
    EXCLUDES superscripts `U+2070..U+207F` so `x⁻¹` stops cleanly before `⁻¹`!
    Returns `some (revBytes, rest, byteLen)` or `none`. -/
def scanUtf8LetterLike : Sym → Option (Sym × Sym × Nat)
  | .cons b0 (.cons b1 rest) =>
    if Nat.beq b0 195 then -- Latin-1 supplement U+00C0..U+00FF excl. × (151) & ÷ (183)
      if Nat.ble 128 b1 && Nat.ble b1 191 && !Nat.beq b1 151 && !Nat.beq b1 183 then
        some (.cons b1 (.cons b0 .nil), rest, 2)
      else none
    else if Nat.beq b0 196 || Nat.beq b0 197 then -- Latin Extended-A U+0100..U+017F
      if Nat.ble 128 b1 && Nat.ble b1 191 then
        some (.cons b1 (.cons b0 .nil), rest, 2)
      else none
    else if Nat.beq b0 206 then -- Greek U+0391..U+03BF excl. Π, Σ, λ
      let okUpper := Nat.ble 145 b1 && Nat.ble b1 169 && !Nat.beq b1 160 && !Nat.beq b1 163
      let okLower := Nat.ble 177 b1 && Nat.ble b1 191 && !Nat.beq b1 187
      if okUpper || okLower then some (.cons b1 (.cons b0 .nil), rest, 2) else none
    else if Nat.beq b0 207 then -- Greek/Coptic U+03C0..U+03FB (incl. ϑ, ϕ, ϖ, ϰ, ϱ, ϵ!)
      if Nat.ble 128 b1 && Nat.ble b1 187 then some (.cons b1 (.cons b0 .nil), rest, 2) else none
    else if Nat.beq b0 225 then -- Polytonic Greek Extended U+1F00..U+1FFE
      match rest with
      | .cons b2 rest3 =>
        if Nat.ble 188 b1 && Nat.ble b1 191 && Nat.ble 128 b2 && Nat.ble b2 191 then
          some (.cons b2 (.cons b1 (.cons b0 .nil)), rest3, 3)
        else none
      | .nil => none
    else if Nat.beq b0 226 then -- Letterlike U+2100..U+214F (ℕ, ℤ, ℚ, ℝ, ℂ, ℓ, ℵ, ℶ, ...)
      match rest with
      | .cons b2 rest3 =>
        let ok :=
          (Nat.beq b1 132 && Nat.ble 128 b2 && Nat.ble b2 191) ||
          (Nat.beq b1 133 && Nat.ble 128 b2 && Nat.ble b2 143)
        if ok then some (.cons b2 (.cons b1 (.cons b0 .nil)), rest3, 3) else none
      | .nil => none
    else if Nat.beq b0 240 then -- 4-byte Mathematical Alphanumeric U+1D400..U+1D7FF (𝒰, 𝒜, 𝕜, 𝕏, 𝔭, ...)
      match rest with
      | .cons b2 (.cons b3 rest4) =>
        if Nat.beq b1 157 && Nat.ble 144 b2 && Nat.ble b2 159 && Nat.ble 128 b3 && Nat.ble b3 191 then
          some (.cons b3 (.cons b2 (.cons b1 (.cons b0 .nil))), rest4, 4)
        else none
      | _ => none
    else
      none
  | _ => none

/-- Cold helper: check Lean 4.37 `isSubScriptAlnum` for identifier continuations (`₀..₉`, `ₐ..ₜ`,
    `ᵢ ᵣ ᵤ ᵥ ᵦ ᵧ ᵨ ᵩ ᵪ`, `ⱼ`). Allowed ONLY in `isIdRest`, NOT `isIdFirst`. -/
def scanUtf8Subscript : Sym → Option (Sym × Sym × Nat)
  | .cons b0 (.cons b1 (.cons b2 rest3)) =>
    if Nat.beq b0 226 && Nat.beq b1 130 &&
       ((Nat.ble 128 b2 && Nat.ble b2 137) || (Nat.ble 144 b2 && Nat.ble b2 156)) then
      some (.cons b2 (.cons b1 (.cons b0 .nil)), rest3, 3)
    else if Nat.beq b0 225 && Nat.beq b1 181 && Nat.ble 162 b2 && Nat.ble b2 170 then
      some (.cons b2 (.cons b1 (.cons b0 .nil)), rest3, 3)
    else if Nat.beq b0 226 && Nat.beq b1 177 && Nat.beq b2 188 then
      some (.cons b2 (.cons b1 (.cons b0 .nil)), rest3, 3)
    else none
  | _ => none

/-! ## Whitespace & Comment Scanners (UTF-8 Bytes, $O(1)$ per Byte) -/

/-- Skip to the end of a `--` line comment on a `Sym` tail in $O(1)$ per byte. -/
def skipLineCommentBytes : Sym → Nat → Bool → (Sym × Nat × Bool)
  | .nil, pos, seenNl => (.nil, pos, seenNl)
  | .cons b rest, pos, seenNl =>
    if Nat.beq b 10 then (rest, Nat.add pos 1, true)
    else skipLineCommentBytes rest (Nat.add pos 1) seenNl

/-- Skip a nested `/- ... -/` block comment on a `Sym` tail in $O(1)$ per byte, tracking
    `seenNl` and the 0-based column after the last newline (`col`). -/
def skipBlockCommentBytes : Nat → Sym → Nat → Nat → Bool → Nat → Option (Sym × Nat × Bool × Nat)
  | 0, _, _, _, _, _ => none
  | _, .nil, _, _, _, _ => none
  | fuel + 1, .cons b0 rest0, pos, nesting, seenNl, col =>
    if Nat.beq b0 47 then
      match rest0 with
      | .cons b1 rest1 =>
        if Nat.beq b1 45 then
          skipBlockCommentBytes fuel rest1 (Nat.add pos 2) (Nat.add nesting 1) seenNl (Nat.add col 2)
        else
          skipBlockCommentBytes fuel rest0 (Nat.add pos 1) nesting seenNl (Nat.add col 1)
      | .nil => none
    else if Nat.beq b0 45 then
      match rest0 with
      | .cons b1 rest1 =>
        if Nat.beq b1 47 then
          if Nat.ble nesting 1 then some (rest1, Nat.add pos 2, seenNl, Nat.add col 2)
          else skipBlockCommentBytes fuel rest1 (Nat.add pos 2) (Nat.sub nesting 1) seenNl (Nat.add col 2)
        else
          skipBlockCommentBytes fuel rest0 (Nat.add pos 1) nesting seenNl (Nat.add col 1)
      | .nil => none
    else if Nat.beq b0 10 then
      skipBlockCommentBytes fuel rest0 (Nat.add pos 1) nesting true 0
    else
      skipBlockCommentBytes fuel rest0 (Nat.add pos 1) nesting seenNl (Nat.add col 1)

/-- Advance past whitespace, `--` line comments, and `/- ... -/` block comments on a `Sym` tail,
    returning `(remainingBytes, nextPos, hasLeadingNewline, colAfterLastNewline)` in a single $O(1)$-per-byte pass! -/
def skipWhitespaceBytes (maxPos : Nat) : Nat → Sym → Nat → Bool → Nat → (Sym × Nat × Bool × Nat)
  | 0, bs, pos, seenNl, col => (bs, pos, seenNl, col)
  | fuel + 1, bs, pos, seenNl, col =>
    match bs with
    | .nil => (.nil, pos, seenNl, col)
    | .cons b0 rest0 =>
      if isSpaceByte b0 then
        if Nat.beq b0 10 then
          skipWhitespaceBytes maxPos fuel rest0 (Nat.add pos 1) true 0
        else if Nat.beq b0 13 then
          skipWhitespaceBytes maxPos fuel rest0 (Nat.add pos 1) seenNl col
        else
          skipWhitespaceBytes maxPos fuel rest0 (Nat.add pos 1) seenNl (Nat.add col 1)
      else if Nat.beq b0 45 then
        match rest0 with
        | .cons b1 rest1 =>
          if Nat.beq b1 45 then
            let (bs', pos', seenNl') := skipLineCommentBytes rest1 (Nat.add pos 2) seenNl
            skipWhitespaceBytes maxPos fuel bs' pos' seenNl' 0
          else (bs, pos, seenNl, col)
        | .nil => (bs, pos, seenNl, col)
      else if Nat.beq b0 47 then
        match rest0 with
        | .cons b1 rest1 =>
          if Nat.beq b1 45 then
            match skipBlockCommentBytes parseFuel rest1 (Nat.add pos 2) 1 seenNl (Nat.add col 2) with
            | some (bs', pos', seenNl', col') => skipWhitespaceBytes maxPos fuel bs' pos' seenNl' col'
            | none                            => (.nil, maxPos, seenNl, col)
          else (bs, pos, seenNl, col)
        | .nil => (bs, pos, seenNl, col)
      else
        (bs, pos, seenNl, col)

/-- Advance past horizontal spaces (`' '` = 32 and `'\t'` = 9) on a `Sym` tail in $O(1)$ per byte. -/
def skipHorizontalWhitespaceBytes : Sym → Nat → (Sym × Nat)
  | .cons b rest, pos =>
    if Nat.beq b 32 || Nat.beq b 9 then
      skipHorizontalWhitespaceBytes rest (Nat.add pos 1)
    else
      (.cons b rest, pos)
  | .nil, pos => (.nil, pos)

/-- Check if a token's leading trivia contained a newline (`'\n'`) in $O(1)$ time! -/
def hasLeadingNewline (stx : Stx) : Bool :=
  match Syntax.getHeadInfoF? 8 stx with
  | some info => info.hasLeadingNewline
  | none => false

/-- Check if there was zero whitespace (and no newline) between the previously consumed
    token (`s.lastTokStop`) and `nextTok`. Enables $O(1)$ Lean 4 spacing disambiguation
    (`Type*`, `a[i]`, `a.f`, `n#w`, `f .ctor`). -/
@[inline] def hasNoSpaceBefore (s : ParserState) (nextTok : Stx) : Bool :=
  match Syntax.getHeadInfoF? 8 nextTok with
  | some (.original false nextStart _) => Nat.beq s.lastTokStop nextStart
  | _ => false

/-- Extract token end byte position (before trailing whitespace) from `Stx`. -/
@[inline] def stxEndPos (stx : Stx) : Nat :=
  match Syntax.getHeadInfoF? 8 stx with
  | some (.original _ _ stopPos) => stopPos
  | _ => 0

@[inline] def mkOriginalSourceInfoFast (hasNl : Bool) (tokStart tokStop : Nat) : FSourceInfo :=
  .original hasNl tokStart tokStop

/-! ## Token Scanners (Numbers, Strings, Chars, Hash Refs, Identifiers, Operators) -/

/-- Scan decimal digits (plus `_` = 95) on a `Sym` tail in $O(1)$ per byte. -/
def scanDecDigitsBytes : Sym → Nat → Sym → (Sym × Sym × Nat)
  | .nil, pos, revAcc => (.nil, revAcc, pos)
  | .cons b rest, pos, revAcc =>
    if isDigitByte b || Nat.beq b 95 then
      scanDecDigitsBytes rest (Nat.add pos 1) (.cons b revAcc)
    else
      (.cons b rest, revAcc, pos)

/-- Scan hex digits (plus `_` = 95) on a `Sym` tail in $O(1)$ per byte. -/
def scanHexDigitsBytes : Sym → Nat → Sym → (Sym × Sym × Nat)
  | .nil, pos, revAcc => (.nil, revAcc, pos)
  | .cons b rest, pos, revAcc =>
    if isHexDigitByte b || Nat.beq b 95 then
      scanHexDigitsBytes rest (Nat.add pos 1) (.cons b revAcc)
    else
      (.cons b rest, revAcc, pos)

/-- Scan binary digits (`0` = 48, `1` = 49, `_` = 95) on a `Sym` tail in $O(1)$ per byte. -/
def scanBinDigitsBytes : Sym → Nat → Sym → (Sym × Sym × Nat)
  | .nil, pos, revAcc => (.nil, revAcc, pos)
  | .cons b rest, pos, revAcc =>
    if Nat.beq b 48 || Nat.beq b 49 || Nat.beq b 95 then
      scanBinDigitsBytes rest (Nat.add pos 1) (.cons b revAcc)
    else
      (.cons b rest, revAcc, pos)

/-- Single-pass decimal digit parser on `Sym` (skipping `_` separators). -/
def parseDecDigitsBytes : Sym → Nat → Bool → Option Nat
  | .nil, acc, true => some acc
  | .nil, _, false  => none
  | .cons b rest, acc, seen =>
    if Nat.beq b 95 then
      parseDecDigitsBytes rest acc seen
    else if isDigitByte b then
      parseDecDigitsBytes rest (Nat.add (Nat.mul acc 10) (Nat.sub b 48)) true
    else
      none

/-- Single-pass hex digit parser on `Sym` (skipping `_` separators). -/
def parseHexDigitsBytes : Sym → Nat → Bool → Option Nat
  | .nil, acc, true => some acc
  | .nil, _, false  => none
  | .cons b rest, acc, seen =>
    if Nat.beq b 95 then
      parseHexDigitsBytes rest acc seen
    else if isHexDigitByte b then
      parseHexDigitsBytes rest (Nat.add (Nat.mul acc 16) (hexDigitValByte b)) true
    else
      none

/-- Single-pass binary digit parser on `Sym` (skipping `_` separators). -/
def parseBinDigitsBytes : Sym → Nat → Bool → Option Nat
  | .nil, acc, true => some acc
  | .nil, _, false  => none
  | .cons b rest, acc, seen =>
    if Nat.beq b 95 then
      parseBinDigitsBytes rest acc seen
    else if Nat.beq b 48 then
      parseBinDigitsBytes rest (Nat.mul acc 2) true
    else if Nat.beq b 49 then
      parseBinDigitsBytes rest (Nat.add (Nat.mul acc 2) 1) true
    else
      none

/-- Parse the numeric value of a scanned `Sym` number literal. -/
def parseNatLiteralSym (raw : Sym) : Option Nat :=
  match raw with
  | .cons b0 (.cons b1 rest) =>
    if Nat.beq b0 48 && (Nat.beq b1 120 || Nat.beq b1 88) then parseHexDigitsBytes rest 0 false
    else if Nat.beq b0 48 && (Nat.beq b1 98 || Nat.beq b1 66) then parseBinDigitsBytes rest 0 false
    else parseDecDigitsBytes raw 0 false
  | _ => parseDecDigitsBytes raw 0 false

/-- Legacy `String` wrapper for `parseNatLiteral` (host / Elab boundary). -/
def parseNatLiteral (raw : String) : Option Nat :=
  parseNatLiteralSym (Sym.ofString raw)

/-- Scan strict hex digits (NO `_`) and return `(rem, revHex, endPos, count)`.
    Used to disambiguate exact 64/128-hex-char Ix content addresses (`#deadbeef...`)
    from `#[]`, `-1#_`, `#Cardinal`, `#check`, etc. -/
def scanStrictHexDigitsBytes : Sym → Nat → Sym → Nat → (Sym × Sym × Nat × Nat)
  | .nil, pos, revAcc, cnt => (.nil, revAcc, pos, cnt)
  | .cons b rest, pos, revAcc, cnt =>
    if isHexDigitByte b then
      scanStrictHexDigitsBytes rest (Nat.add pos 1) (.cons b revAcc) (Nat.add cnt 1)
    else
      (.cons b rest, revAcc, pos, cnt)

/-- Scan octal digits (`0..7`, `_`) on a `Sym` tail. -/
def scanOctDigitsBytes : Sym → Nat → Sym → (Sym × Sym × Nat)
  | .nil, pos, revAcc => (.nil, revAcc, pos)
  | .cons b rest, pos, revAcc =>
    if (Nat.ble 48 b && Nat.ble b 55) || Nat.beq b 95 then
      scanOctDigitsBytes rest (Nat.add pos 1) (.cons b revAcc)
    else
      (.cons b rest, revAcc, pos)

/-- Single-pass octal digit parser on `Sym`. -/
def parseOctDigitsBytes : Sym → Nat → Bool → Option Nat
  | .nil, acc, true => some acc
  | .nil, _, false  => none
  | .cons b rest, acc, seen =>
    if Nat.beq b 95 then parseOctDigitsBytes rest acc seen
    else if Nat.ble 48 b && Nat.ble b 55 then
      parseOctDigitsBytes rest (Nat.add (Nat.mul acc 8) (Nat.sub b 48)) true
    else none

/-- Scan a base-10, hex (`0x`), octal (`0o`), binary (`0b`), or scientific/float numeric literal.
    Only enters `0x`/`0b`/`0o` radix mode when immediately followed by a valid digit of that radix,
    preventing false errors on Stacks tags like `@[stacks 0BMJ]`! -/
def scanNumberBytes : Sym → Nat → Option (Sym × Sym × Nat)
  | .cons b0 (.cons b1 rest), pos =>
    let isHexStart := Nat.beq b0 48 && (Nat.beq b1 120 || Nat.beq b1 88) &&
      match rest with | .cons d _ => isHexDigitByte d | .nil => false
    let isBinStart := Nat.beq b0 48 && (Nat.beq b1 98 || Nat.beq b1 66) &&
      match rest with | .cons d _ => Nat.beq d 48 || Nat.beq d 49 | .nil => false
    let isOctStart := Nat.beq b0 48 && (Nat.beq b1 111 || Nat.beq b1 79) &&
      match rest with | .cons d _ => Nat.ble 48 d && Nat.ble d 55 | .nil => false
    if isHexStart then
      let (rem, revHex, endPos) := scanHexDigitsBytes rest (Nat.add pos 2) .nil
      match parseHexDigitsBytes (Sym.reverse revHex) 0 false with
      | some n =>
        let fuel := Nat.add (Nat.mul (Sym.length revHex) 2) 1
        some (Sym.ofNatAux fuel n .nil, rem, endPos)
      | none => none
    else if isBinStart then
      let (rem, revBin, endPos) := scanBinDigitsBytes rest (Nat.add pos 2) .nil
      match parseBinDigitsBytes (Sym.reverse revBin) 0 false with
      | some n =>
        let fuel := Nat.add (Sym.length revBin) 1
        some (Sym.ofNatAux fuel n .nil, rem, endPos)
      | none => none
    else if isOctStart then
      let (rem, revOct, endPos) := scanOctDigitsBytes rest (Nat.add pos 2) .nil
      match parseOctDigitsBytes (Sym.reverse revOct) 0 false with
      | some n =>
        let fuel := Nat.add (Sym.length revOct) 1
        some (Sym.ofNatAux fuel n .nil, rem, endPos)
      | none => none
    else
      let (rem1, revDec, endPos1) := scanDecDigitsBytes (.cons b0 (.cons b1 rest)) pos .nil
      -- Optional fractional part `.digits` (ONLY when `.` is immediately followed by a digit, NOT `.field`!)
      let (rem2, rev2, endPos2) :=
        match rem1 with
        | .cons 46 (.cons d afterD) =>
          if isDigitByte d then
            scanDecDigitsBytes afterD (Nat.add endPos1 2) (.cons d (.cons 46 revDec))
          else (rem1, revDec, endPos1)
        | _ => (rem1, revDec, endPos1)
      -- Optional scientific exponent `e[+-]?digits`
      let (rem3, rev3, endPos3) :=
        match rem2 with
        | .cons eByte afterE =>
          if Nat.beq eByte 101 || Nat.beq eByte 69 then
            match afterE with
            | .cons signB (.cons d afterD) =>
              if (Nat.beq signB 43 || Nat.beq signB 45) && isDigitByte d then
                scanDecDigitsBytes afterD (Nat.add endPos2 3) (.cons d (.cons signB (.cons eByte rev2)))
              else if isDigitByte signB then
                scanDecDigitsBytes (.cons d afterD) (Nat.add endPos2 2) (.cons signB (.cons eByte rev2))
              else (rem2, rev2, endPos2)
            | .cons d .nil =>
              if isDigitByte d then (.nil, .cons d (.cons eByte rev2), Nat.add endPos2 2)
              else (rem2, rev2, endPos2)
            | _ => (rem2, rev2, endPos2)
          else (rem2, rev2, endPos2)
        | .nil => (.nil, rev2, endPos2)
      some (Sym.reverse rev3, rem3, endPos3)
  | bs, pos =>
    let (rem, revDec, endPos) := scanDecDigitsBytes bs pos .nil
    some (Sym.reverse revDec, rem, endPos)

/-- Encode a Unicode codepoint as reversed UTF-8 bytes prepended to `acc` (for `\xHH` / `\uHHHH` escapes). -/
def pushCodepointUtf8Rev (cp : Nat) (acc : Sym) : Sym :=
  if Nat.blt cp 128 then
    .cons cp acc
  else if Nat.blt cp 2048 then
    .cons (Nat.add 128 (Nat.mod cp 64)) (.cons (Nat.add 192 (Nat.div cp 64)) acc)
  else if Nat.blt cp 65536 then
    let b2 := Nat.add 128 (Nat.mod cp 64)
    let b1 := Nat.add 128 (Nat.mod (Nat.div cp 64) 64)
    let b0 := Nat.add 224 (Nat.div cp 4096)
    .cons b2 (.cons b1 (.cons b0 acc))
  else
    let b3 := Nat.add 128 (Nat.mod cp 64)
    let b2 := Nat.add 128 (Nat.mod (Nat.div cp 64) 64)
    let b1 := Nat.add 128 (Nat.mod (Nat.div cp 4096) 64)
    let b0 := Nat.add 240 (Nat.div cp 262144)
    .cons b3 (.cons b2 (.cons b1 (.cons b0 acc)))

/-- Scan a string literal starting after the opening `"` on a `Sym` tail (supports Lean 4
    multi-line strings and `\n`/`\t`/`\r`/`\\`/`\"`/`\'`/`\0`/`\xHH`/`\uHHHH` escapes). -/
def scanStringLitBytes : Sym → Nat → Sym → Option (Sym × Sym × Nat)
  | .nil, _, _ => none
  | .cons b rest, pos, acc =>
    if Nat.beq b 34 then
      some (Sym.reverse acc, rest, Nat.add pos 1)
    else if Nat.beq b 92 then
      match rest with
      | .nil => none
      | .cons esc rest2 =>
        if Nat.beq esc 110 then scanStringLitBytes rest2 (Nat.add pos 2) (.cons 10 acc)
        else if Nat.beq esc 116 then scanStringLitBytes rest2 (Nat.add pos 2) (.cons 9 acc)
        else if Nat.beq esc 114 then scanStringLitBytes rest2 (Nat.add pos 2) (.cons 13 acc)
        else if Nat.beq esc 92 then scanStringLitBytes rest2 (Nat.add pos 2) (.cons 92 acc)
        else if Nat.beq esc 34 then scanStringLitBytes rest2 (Nat.add pos 2) (.cons 34 acc)
        else if Nat.beq esc 39 then scanStringLitBytes rest2 (Nat.add pos 2) (.cons 39 acc)
        else if Nat.beq esc 48 then scanStringLitBytes rest2 (Nat.add pos 2) (.cons 0 acc)
        else if Nat.beq esc 120 then
          match rest2 with
          | .cons d1 (.cons d2 rest4) =>
            if isHexDigitByte d1 && isHexDigitByte d2 then
              let cp := Nat.add (Nat.mul (hexDigitValByte d1) 16) (hexDigitValByte d2)
              scanStringLitBytes rest4 (Nat.add pos 4) (pushCodepointUtf8Rev cp acc)
            else none
          | _ => none
        else if Nat.beq esc 117 then
          match rest2 with
          | .cons d1 (.cons d2 (.cons d3 (.cons d4 rest6))) =>
            if isHexDigitByte d1 && isHexDigitByte d2 && isHexDigitByte d3 && isHexDigitByte d4 then
              let hi := Nat.add (Nat.mul (hexDigitValByte d1) 16) (hexDigitValByte d2)
              let lo := Nat.add (Nat.mul (hexDigitValByte d3) 16) (hexDigitValByte d4)
              let cp := Nat.add (Nat.mul hi 256) lo
              scanStringLitBytes rest6 (Nat.add pos 6) (pushCodepointUtf8Rev cp acc)
            else none
          | _ => none
        else
          scanStringLitBytes rest2 (Nat.add pos 2) (.cons esc acc)
    else
      scanStringLitBytes rest (Nat.add pos 1) (.cons b acc)

/-- Scan a character literal starting after the opening `'` on a `Sym` tail. -/
def scanCharLitBytes : Sym → Nat → Option (Sym × Sym × Nat)
  | .cons b0 rest0, pos =>
    if Nat.beq b0 92 then
      match rest0 with
      | .cons 120 (.cons d1 (.cons d2 (.cons 39 rest4))) =>
        if isHexDigitByte d1 && isHexDigitByte d2 then
          let cp := Nat.add (Nat.mul (hexDigitValByte d1) 16) (hexDigitValByte d2)
          some (Sym.reverse (pushCodepointUtf8Rev cp .nil), rest4, Nat.add pos 5)
        else none
      | .cons 117 (.cons d1 (.cons d2 (.cons d3 (.cons d4 (.cons 39 rest6))))) =>
        if isHexDigitByte d1 && isHexDigitByte d2 && isHexDigitByte d3 && isHexDigitByte d4 then
          let hi := Nat.add (Nat.mul (hexDigitValByte d1) 16) (hexDigitValByte d2)
          let lo := Nat.add (Nat.mul (hexDigitValByte d3) 16) (hexDigitValByte d4)
          let cp := Nat.add (Nat.mul hi 256) lo
          some (Sym.reverse (pushCodepointUtf8Rev cp .nil), rest6, Nat.add pos 7)
        else none
      | .cons esc (.cons q rest2) =>
        if Nat.beq q 39 then
          let outByte :=
            if Nat.beq esc 110 then 10
            else if Nat.beq esc 116 then 9
            else if Nat.beq esc 114 then 13
            else if Nat.beq esc 92 then 92
            else if Nat.beq esc 39 then 39
            else if Nat.beq esc 34 then 34
            else if Nat.beq esc 48 then 0
            else esc
          some (.cons outByte .nil, rest2, Nat.add pos 3)
        else none
      | _ => none
    else if Nat.blt b0 128 then
      match rest0 with
      | .cons q rest1 =>
        if Nat.beq q 39 && !Nat.beq b0 39 && !Nat.beq b0 92 then
          some (.cons b0 .nil, rest1, Nat.add pos 2)
        else none
      | _ => none
    else if Nat.ble 194 b0 && Nat.ble b0 223 then
      match rest0 with
      | .cons b1 (.cons q rest2) =>
        if Nat.beq q 39 then some (.cons b0 (.cons b1 .nil), rest2, Nat.add pos 3) else none
      | _ => none
    else if Nat.ble 224 b0 && Nat.ble b0 239 then
      match rest0 with
      | .cons b1 (.cons b2 (.cons q rest3)) =>
        if Nat.beq q 39 then some (.cons b0 (.cons b1 (.cons b2 .nil)), rest3, Nat.add pos 4) else none
      | _ => none
    else
      match rest0 with
      | .cons b1 (.cons b2 (.cons b3 (.cons q rest4))) =>
        if Nat.beq q 39 then some (.cons b0 (.cons b1 (.cons b2 (.cons b3 .nil))), rest4, Nat.add pos 5) else none
      | _ => none
  | .nil, _ => none

/-- Scan `[isIdRest]*` on a `Sym` tail in $O(1)$ per byte (fast ASCII loop + cold UTF-8
    `isLetterLike` & `isSubScriptAlnum` fallback). -/
def scanIdentRestBytes : Nat → Sym → Nat → Sym → (Sym × Sym × Nat)
  | 0, bs, pos, revAcc => (bs, Sym.reverse revAcc, pos)
  | _, .nil, pos, revAcc => (.nil, Sym.reverse revAcc, pos)
  | fuel + 1, .cons b rest, pos, revAcc =>
    if isAsciiIdRestByte b then
      scanIdentRestBytes fuel rest (Nat.add pos 1) (.cons b revAcc)
    else if Nat.ble 195 b then
      match scanUtf8LetterLike (.cons b rest) with
      | some (revU, restU, uLen) =>
        scanIdentRestBytes fuel restU (Nat.add pos uLen) (Sym.append revU revAcc)
      | none =>
        match scanUtf8Subscript (.cons b rest) with
        | some (revS, restS, sLen) =>
          scanIdentRestBytes fuel restS (Nat.add pos sLen) (Sym.append revS revAcc)
        | none =>
          (.cons b rest, Sym.reverse revAcc, pos)
    else
      (.cons b rest, Sym.reverse revAcc, pos)

/-- Scan an escaped identifier component `«...»` starting after `«` (`194, 171`). -/
def scanEscapedIdentBytes : Sym → Nat → Sym → Option (Sym × Sym × Nat)
  | .nil, _, _ => none
  | .cons b0 rest0, pos, revAcc =>
    if Nat.beq b0 194 then
      match rest0 with
      | .cons b1 rest1 =>
        if Nat.beq b1 187 then
          some (rest1, Sym.reverse revAcc, Nat.add pos 2)
        else
          scanEscapedIdentBytes rest0 (Nat.add pos 1) (.cons b0 revAcc)
      | .nil => none
    else
      scanEscapedIdentBytes rest0 (Nat.add pos 1) (.cons b0 revAcc)

/-- Cold helper: scan an escaped identifier component `«...»` starting after `«`. -/
def scanEscapedIdentComponent (bs : Sym) (pos : Nat) : Option (Sym × Sym × Nat) :=
  match scanEscapedIdentBytes bs (Nat.add pos 2) .nil with
  | some (rem, partSym, endPos) => some (partSym, rem, endPos)
  | none => none

/-- Cold helper: scan the reserved `IxVCS` conflict marker `#merge` starting after `'#'` (35). -/
def scanMergeIdentComponent (bs : Sym) (pos : Nat) : Option (Sym × Sym × Nat) :=
  match Sym.dropPrefix (s% "merge") bs with
  | none => none
  | some rem =>
    match rem with
    | .cons nextB _ =>
      if isAsciiIdRestByte nextB then none
      else some (s% "#merge", rem, Nat.add pos 6)
    | .nil =>
      some (s% "#merge", .nil, Nat.add pos 6)

/-- Scan a single identifier component on a `Sym` tail in $O(1)$ per byte.
    Returns `some (partSym, remainingBytes, nextPos)` or `none`. -/
def scanOneIdentComponentBytes : Sym → Nat → Option (Sym × Sym × Nat)
  | .nil, _ => none
  | .cons b rest, pos =>
    if isAsciiIdFirstByte b then
      let (rem, partSym, endPos) := scanIdentRestBytes parseFuel rest (Nat.add pos 1) (.cons b .nil)
      some (partSym, rem, endPos)
    else if Nat.beq b 35 then
      scanMergeIdentComponent rest pos
    else if Nat.beq b 194 then
      match rest with
      | .cons b1 rest1 =>
        if Nat.beq b1 171 then scanEscapedIdentComponent rest1 pos else none
      | .nil => none
    else if Nat.ble 195 b then
      match scanUtf8LetterLike (.cons b rest) with
      | some (revU, restU, uLen) =>
        let (rem, partSym, endPos) := scanIdentRestBytes parseFuel restU (Nat.add pos uLen) revU
        some (partSym, rem, endPos)
      | none => none
    else
      none

/-- Scan dotted identifier components `A.B.c` on a `Sym` tail in $O(1)$ per byte. -/
def scanHierarchicalIdentBytesAux : Nat → Sym → Nat → FName → (FName × Sym × Nat)
  | 0, bs, pos, acc => (acc, bs, pos)
  | fuel + 1, .cons b rest, pos, acc =>
    if Nat.beq b 46 then
      match scanOneIdentComponentBytes rest (Nat.add pos 1) with
      | some (partSym, rem, nextPos) =>
        scanHierarchicalIdentBytesAux fuel rem nextPos (FName.mkStr acc partSym)
      | none =>
        (acc, .cons b rest, pos)
    else
      (acc, .cons b rest, pos)
  | _, .nil, pos, acc => (acc, .nil, pos)

def scanHierarchicalIdentBytes (bs : Sym) (pos : Nat) :
    Option (FName × Sym × Sym × Nat × Bool) :=
  match scanOneIdentComponentBytes bs pos with
  | none => none
  | some (firstPart, rem1, pos1) =>
    let firstName := FName.simple firstPart
    let (fullName, remEnd, endPos) := scanHierarchicalIdentBytesAux 64 rem1 pos1 firstName
    some (fullName, firstPart, remEnd, endPos, Nat.beq endPos pos1)

/-- Check if `sym : Sym` is a reserved keyword in `defaultKeywords` or `env.keywords`. -/
def isKeywordSym (env : IxParserEnv) (sym : Sym) : Bool :=
  if isDefaultKeyword sym then true
  else
    match env.keywords.children with
    | .nil => false
    | _ =>
      match env.keywords.findExact? sym with
      | some true => true
      | _ => false

/-- Construct the updated `ParserState` after scanning a token `tok` spanning `[leadStart, trailStop)`
    with remaining bytes `afterBytes` and leading column `tokCol` (updated into `currLineIndent`
    when `hasNl` is true). -/
def mkScannedState (s : ParserState) (leadStart trailStop : Nat) (afterBytes : Sym)
    (tok : Stx) (hasNl : Bool) (tokCol : Nat) : ParserState :=
  match s with
  | ⟨⟨rev, len⟩, lhsPrec, _, _, _, _, _, lineInd⟩ =>
    let nextLineInd := if hasNl then tokCol else lineInd
    ⟨⟨tok :: rev, Nat.add len 1⟩, lhsPrec, trailStop, afterBytes,
      ⟨true, leadStart, trailStop, tok, afterBytes, tokCol⟩, none, stxEndPos tok, nextLineInd⟩

/-- Cold helper: scan a content-hash `#<64-or-128-hex>`, string `"..."`, or char `'c'` literal.
    Disambiguates `#<hex>` strictly by requiring EXACTLY 64 or 128 consecutive hex digits NOT
    followed by an identifier continuation byte, eliminating collisions with `#[]`, `-1#_`,
    `#Cardinal`, `#check`, `#guard_msgs`, `#adaptation_note`, etc.! -/
def scanSpecialLitToken (s : ParserState) (leadStart tokStart : Nat) (hasNl : Bool) (tokCol : Nat)
    (b0 : Nat) (tokBytes restTokBytes : Sym) : Option ParserState :=
  -- 1. Content-hash reference `#<exact-64-or-128-hex-digits>`
  if Nat.beq b0 35 then
    match restTokBytes with
    | .cons d _ =>
      if isHexDigitByte d then
        let (afterHex, revHex, hexEnd, hexCnt) :=
          scanStrictHexDigitsBytes restTokBytes (Nat.add tokStart 1) .nil 0
        let followedByIdRest := match afterHex with
          | .cons nb _ => isAsciiIdRestByte nb
          | .nil => false
        if (Nat.beq hexCnt 64 || Nat.beq hexCnt 128) && !followedByIdRest then
          let (afterTrail, trailStop) := skipHorizontalWhitespaceBytes afterHex hexEnd
          let info := mkOriginalSourceInfoFast hasNl tokStart hexEnd
          let tok := Syntax.mkNodeF SyntaxKindF.hashRef (.scons (Syntax.mkAtomF info (Sym.reverse revHex)) .snil) info
          some (mkScannedState s leadStart trailStop afterTrail tok hasNl tokCol)
        else none
      else none
    | .nil => none
  -- 2. String literal `"..."`
  else if Nat.beq b0 34 then
    match scanStringLitBytes restTokBytes (Nat.add tokStart 1) .nil with
    | some (decoded, afterStr, tokStop) =>
      let (afterTrail, trailStop) := skipHorizontalWhitespaceBytes afterStr tokStop
      let info := mkOriginalSourceInfoFast hasNl tokStart tokStop
      let tok := Syntax.mkNodeF SyntaxKindF.strLit (.scons (Syntax.mkAtomF info decoded) .snil) info
      some (mkScannedState s leadStart trailStop afterTrail tok hasNl tokCol)
    | none =>
      some (s.setPos tokStart tokBytes |>.mkUnexpectedError (s% "unterminated string literal"))
  -- 3. Character literal `'c'`
  else if Nat.beq b0 39 then
    match scanCharLitBytes restTokBytes (Nat.add tokStart 1) with
    | some (decodedSym, afterChar, tokStop) =>
      let (afterTrail, trailStop) := skipHorizontalWhitespaceBytes afterChar tokStop
      let info := mkOriginalSourceInfoFast hasNl tokStart tokStop
      let tok := Syntax.mkNodeF SyntaxKindF.charLit (.scons (Syntax.mkAtomF info decodedSym) .snil) info
      some (mkScannedState s leadStart trailStop afterTrail tok hasNl tokCol)
    | none => none
  else
    none

/-- Core token scanner: reads one token directly from `s.remBytes : Sym` in $O(1)$ per byte! -/
def scanNextToken (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let c := ctx.inputCtx
  let leadStart := s.pos
  let leadBytes := s.remBytes
  match skipWhitespaceBytes c.size parseFuel leadBytes leadStart false 0 with
  | (tokBytes, tokStart, hasNl, tokCol) =>
    match tokBytes with
    | .nil =>
      s.setPos tokStart .nil |>.mkEOIError
    | .cons b0 restTokBytes =>
      -- 1..3. Cold special literals (`#<hex>`, `"..."`, `'c'`)
      match scanSpecialLitToken s leadStart tokStart hasNl tokCol b0 tokBytes restTokBytes with
      | some st => st
      | none =>
        -- 4. Numeric literal `0..9`
        if isDigitByte b0 then
          match scanNumberBytes tokBytes tokStart with
          | some (numSym, afterNum, tokStop) =>
            let (afterTrail, trailStop) := skipHorizontalWhitespaceBytes afterNum tokStop
            let info := mkOriginalSourceInfoFast hasNl tokStart tokStop
            let tok := Syntax.mkNodeF SyntaxKindF.numLit (.scons (Syntax.mkAtomF info numSym) .snil) info
            mkScannedState s leadStart trailStop afterTrail tok hasNl tokCol
          | none =>
            s.setPos tokStart tokBytes |>.mkUnexpectedError (s% "invalid numeric literal")
        -- 5. Identifier or keyword (ASCII fast-path, UTF-8 letter, `«...»`, or `#merge`)
        else
          let isGuillemet := Nat.beq b0 194 && match restTokBytes with | .cons b1 _ => Nat.beq b1 171 | .nil => false
          let maybeIdent :=
            isAsciiIdFirstByte b0 || isGuillemet || Nat.beq b0 35 || Nat.ble 195 b0
          let identRes := if maybeIdent then scanHierarchicalIdentBytes tokBytes tokStart else none
          match identRes with
          | some (name, firstPart, afterIdent, tokStop, isSinglePart) =>
            let (afterTrail, trailStop) := skipHorizontalWhitespaceBytes afterIdent tokStop
            let info := mkOriginalSourceInfoFast hasNl tokStart tokStop
            let isSingleUnescaped := !isGuillemet && isSinglePart
            let tok :=
              if isSingleUnescaped && (Sym.beq firstPart (s% "#merge") || isKeywordSym ctx.env firstPart) then
                Syntax.mkAtomF info firstPart
              else
                Syntax.mkIdentF info firstPart name
            mkScannedState s leadStart trailStop afterTrail tok hasNl tokCol
          | none =>
            -- 6. Operator / punctuation symbol: O(1) default table + optional custom `ctx.env.tokens` trie
            let defaultHit := matchDefaultTokenBytes tokStart tokBytes
            let bestHit :=
              match ctx.env.tokens.children with
              | .nil => defaultHit
              | _ =>
                match Trie.matchPrefixBytes tokStart none tokBytes ctx.env.tokens, defaultHit with
                | some c@(_, cStop, _), some d@(_, dStop, _) =>
                  if Nat.ble dStop cStop then some c else some d
                | some c, none => some c
                | none, d => d
            match bestHit with
            | some (sym, tokStop, afterSym) =>
              let (afterTrail, trailStop) := skipHorizontalWhitespaceBytes afterSym tokStop
              let info := mkOriginalSourceInfoFast hasNl tokStart tokStop
              let tok := Syntax.mkAtomF info sym
              mkScannedState s leadStart trailStop afterTrail tok hasNl tokCol
            | none =>
              s.setPos tokStart tokBytes |>.mkUnexpectedError (s% "unexpected character")

/-- Read one token using the single-token cache when `s.cache.valid && s.cache.startPos == s.pos`. -/
def tokenFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, pos, _, cache, err, _, lineInd⟩ =>
    if cache.valid && Nat.beq cache.startPos pos then
      let nextLineInd := if hasLeadingNewline cache.token then cache.tokCol else lineInd
      match stack.push cache.token with
      | ⟨rev', len'⟩ =>
        ⟨⟨rev', len'⟩, lhsPrec, cache.stopPos, cache.afterBytes, cache, err, stxEndPos cache.token, nextLineInd⟩
    else
      scanNextToken ctx s

/-- Peek at the next token without consuming it (returns `(Option Stx, updatedCacheState)`). -/
def peekToken (ctx : IxParserContext) (s : ParserState) : Option Stx × ParserState :=
  match s with
  | ⟨stack, lhsPrec, iniPos, iniBytes, cache, err, lastStop, lineInd⟩ =>
    if err.isNone && cache.valid && Nat.beq cache.startPos iniPos then
      (some cache.token, s)
    else
      let s' := scanNextToken ctx s
      if s'.hasError then
        (none, ⟨stack, lhsPrec, iniPos, iniBytes, s'.cache, none, lastStop, lineInd⟩)
      else
        (some s'.cache.token, ⟨stack, lhsPrec, iniPos, iniBytes, s'.cache, none, lastStop, lineInd⟩)

/-- Return the 0-based column of the peeked token when `hasLeadingNewline` is true (O(1) from cache!). -/
@[inline] def peekedTokCol (s : ParserState) : Nat :=
  s.cache.tokCol

@[inline] def bindPeek (ctx : IxParserContext) (s : ParserState)
    (k : Option Stx → ParserState → α) : α :=
  let (tok?, s') := peekToken ctx s
  k tok? s'

/-- Pure token predicates avoiding deep nested `ByteList` pattern-match decision trees. -/
@[inline] def stxIsAtom (stx : Stx) (sym : Sym) : Bool :=
  match stx with
  | .atom _ v => Sym.beq v sym
  | _ => false

@[inline] def stxIsWord (stx : Stx) (sym : Sym) : Bool :=
  match stx with
  | .atom _ v => Sym.beq v sym
  | .ident _ _ (.str .anon v) => Sym.beq v sym
  | _ => false

@[inline] def stxIsIdent (stx : Stx) : Bool :=
  match stx with
  | .ident .. => true
  | _ => false

@[inline] def tokIsAtom (tok? : Option Stx) (sym : Sym) : Bool :=
  match tok? with
  | some (.atom _ v) => Sym.beq v sym
  | _ => false

@[inline] def tokIsWord (tok? : Option Stx) (sym : Sym) : Bool :=
  match tok? with
  | some (.atom _ v) => Sym.beq v sym
  | some (.ident _ _ (.str .anon v)) => Sym.beq v sym
  | _ => false

@[inline] def tokIsIdent (tok? : Option Stx) : Bool :=
  match tok? with
  | some (.ident ..) => true
  | _ => false

/-- Check if the input is at EOI (after skipping whitespace and comments) directly on `s.remBytes`. -/
def atEOI (ctx : IxParserContext) (s : ParserState) : Bool :=
  let (rem, _, _, _) := skipWhitespaceBytes ctx.inputCtx.size parseFuel s.remBytes s.pos false 0
  Sym.isEmpty rem

/-! ## Core Combinators -/

def nodeFn (k : FName) (p : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  (p ctx s).mkNode k iniSz

def atomicFn (p : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let iniLastStop := s.lastTokStop
  let iniLineInd := s.currLineIndent
  let s' := p ctx s
  if s'.hasError then
    match s' with
    | ⟨stack', lhsPrec', _, _, cache', err', _, _⟩ =>
      match stack'.shrink iniSz with
      | ⟨rev', len'⟩ => ⟨⟨rev', len'⟩, lhsPrec', iniPos, iniBytes, cache', err', iniLastStop, iniLineInd⟩
  else
    s'

def orelseFn (p q : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s1 := p ctx s
  match s1.errorMsg with
  | none => s1
  | some e1 =>
    if !Nat.beq s1.pos iniPos then
      s1
    else
      let sRestored := s1.restore iniSz iniPos iniBytes
      let s2 := q ctx sRestored
      match s2.errorMsg with
      | none => s2
      | some e2 => s2.setError (ParserError.merge e1 e2)

def tryOrElseFn (p q : ParserFn) : ParserFn :=
  orelseFn (atomicFn p) q

def seqFn (p q : ParserFn) : ParserFn := fun ctx s =>
  let s' := p ctx s
  if s'.hasError then s' else q ctx s'

def optionalFn (p : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s' := p ctx s
  if s'.hasError && Nat.beq s'.pos iniPos then
    (s'.restore iniSz iniPos iniBytes).mkNode SyntaxKindF.nullKind iniSz
  else
    s'.mkNode SyntaxKindF.nullKind iniSz

/-! ## Primitive Token Parsers -/

/-- Expect a specific `.atom` symbol `sym : Sym`. -/
def symbolFn (sym : Sym) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s' := tokenFn ctx s
  if s'.hasError then
    s'.mkErrorAt sym iniPos iniSz iniBytes
  else
    match s'.stxStack.back with
    | .atom _ v =>
      if Sym.beq v sym then s'
      else s'.mkErrorAt sym iniPos iniSz iniBytes
    | _ => s'.mkErrorAt sym iniPos iniSz iniBytes

/-- Expect a specific non-reserved identifier word (e.g., soft keyword like `borrow`). -/
def nonReservedSymbolFn (sym : Sym) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s' := tokenFn ctx s
  if s'.hasError then
    s'.mkErrorAt sym iniPos iniSz iniBytes
  else
    match s'.stxStack.back with
    | .ident info _ (.str .anon v) =>
      if Sym.beq v sym then
        let s' := s'.popSyntax
        s'.pushSyntax (.atom info sym)
      else
        s'.mkErrorAt sym iniPos iniSz iniBytes
    | .atom _ v =>
      if Sym.beq v sym then s'
      else s'.mkErrorAt sym iniPos iniSz iniBytes
    | _ => s'.mkErrorAt sym iniPos iniSz iniBytes

/-- Expect an identifier token (`.ident`). -/
def identFn : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s' := tokenFn ctx s
  if s'.hasError then
    s'.mkErrorAt (s% "identifier") iniPos iniSz iniBytes
  else
    match s'.stxStack.back with
    | .ident .. => s'
    | _         => s'.mkErrorAt (s% "identifier") iniPos iniSz iniBytes

/-- Expect a numeric literal token (`SyntaxKindF.numLit`). -/
def numLitFn : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s' := tokenFn ctx s
  if s'.hasError then
    s'.mkErrorAt (s% "numeric literal") iniPos iniSz iniBytes
  else if Syntax.isOfKindF s'.stxStack.back SyntaxKindF.numLit then
    s'
  else
    s'.mkErrorAt (s% "numeric literal") iniPos iniSz iniBytes

/-- Expect a string literal token (`SyntaxKindF.strLit`). -/
def strLitFn : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s' := tokenFn ctx s
  if s'.hasError then
    s'.mkErrorAt (s% "string literal") iniPos iniSz iniBytes
  else if Syntax.isOfKindF s'.stxStack.back SyntaxKindF.strLit then
    s'
  else
    s'.mkErrorAt (s% "string literal") iniPos iniSz iniBytes

/-- Expect a character literal token (`SyntaxKindF.charLit`). -/
def charLitFn : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s' := tokenFn ctx s
  if s'.hasError then
    s'.mkErrorAt (s% "character literal") iniPos iniSz iniBytes
  else if Syntax.isOfKindF s'.stxStack.back SyntaxKindF.charLit then
    s'
  else
    s'.mkErrorAt (s% "character literal") iniPos iniSz iniBytes

/-- Expect a content-hash reference token (`#<hex-digits>`, `SyntaxKindF.hashRef`). -/
def hashRefFn : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let s' := tokenFn ctx s
  if s'.hasError then
    s'.mkErrorAt (s% "content-hash reference") iniPos iniSz iniBytes
  else if Syntax.isOfKindF s'.stxStack.back SyntaxKindF.hashRef then
    s'
  else
    s'.mkErrorAt (s% "content-hash reference") iniPos iniSz iniBytes

/-- Run `p` with a modified minimum precedence `prec`. -/
def withPrecFn (prec : Nat) (p : ParserFn) (ctx : IxParserContext) (s : ParserState) :
    ParserState :=
  match ctx with
  | ⟨inputCtx, env, _, inNorm, inAbs⟩ => p ⟨inputCtx, env, prec, inNorm, inAbs⟩ s

/-- Run `p` with `inNorm` set (so a closing `‖` inside `‖e‖` is not misread as an argument). -/
def withInNormFn (flag : Bool) (p : ParserFn) (ctx : IxParserContext) (s : ParserState) :
    ParserState :=
  match ctx with
  | ⟨inputCtx, env, prec, _, inAbs⟩ => p ⟨inputCtx, env, prec, flag, inAbs⟩ s

/-! ## First-Order Specialized Token Loops (Zero `Defun` Closures + `FuelErase`-Ready) -/

/-- First-order zero-or-more `identFn` loop. -/
def manyIdentLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := identFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyIdentLoop ctx s' fuel

def many1IdentFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := identFn ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyIdentLoop ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order comma-separated `identFn` loop (`ident ("," ident)*`). -/
def sepByIdentCommaLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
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
      let sElem := identFn ctx sAfterSep
      if sElem.hasError then sElem
      else sepByIdentCommaLoop ctx sElem fuel

def sepBy1IdentCommaFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := identFn ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (sepByIdentCommaLoop ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order same-line `identFn` loop (stops at leading newline). -/
def sameLineIdentFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun tok? s =>
    match tok? with
    | some tok@(.ident ..) =>
      if hasLeadingNewline tok then s.mkUnexpectedError (s% "expected identifier on same line")
      else tokenFn ctx s
    | _ => s.mkUnexpectedError (s% "expected identifier")

def manySameLineIdentLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := sameLineIdentFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manySameLineIdentLoop ctx s' fuel

def many1SameLineIdentFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := sameLineIdentFn ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manySameLineIdentLoop ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

end Ix.Frontend.Parser

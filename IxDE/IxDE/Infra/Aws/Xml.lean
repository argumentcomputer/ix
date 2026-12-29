/-!
# `IxDE.Infra.Aws.Xml` — Single-Pass, Comment/CDATA/PI-Safe Pure-Lean XML Decoder

Minimal zero-dependency XML response decoder used strictly at the outer EC2/S3 HTTP
adapter boundary (ZERO `partial`, ZERO `unsafe`, ZERO JSON):
- **Single-pass left-to-right `unescapeXml`** (closes P1-15: `&amp;lt;` decodes to
  `&lt;`, NEVER `<`! Also supports decimal/hex numeric character references in one pass).
- **Comment (`<!--...-->`), CDATA (`<![CDATA[...]]>`), processing instruction (`<?...?>`),
  and declaration (`<!...>`) aware scanner** so spoofed tags inside comments/CDATA/PIs
  can NEVER hijack parsed EC2/S3 responses.
- Quoted-attribute-aware tag close scanning (`<tag attr="a>b">`).

Standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.Infra.Aws.Xml

private def sliceStartsWith (cs : Array Char) (pos : Nat) (pat : Array Char) : Bool := Id.run do
  if pos + pat.size > cs.size then return false
  for j in [:pat.size] do
    if cs[pos + j]! != pat[j]! then return false
  return true

private def findSubstrFrom (cs : Array Char) (start : Nat) (pat : Array Char) : Option Nat := Id.run do
  if pat.isEmpty then return some start
  if start + pat.size > cs.size then return none
  let limit := cs.size - pat.size + 1
  for i in [start:limit] do
    if sliceStartsWith cs i pat then return some i
  return none

private def sliceToString (cs : Array Char) (start stop : Nat) : String := Id.run do
  let mut out : Array Char := Array.emptyWithCapacity (stop - start)
  for i in [start:stop] do
    if i < cs.size then
      out := out.push cs[i]!
  return String.ofList out.toList

private def patAmp : Array Char := "&amp;".toList.toArray
private def patLt : Array Char := "&lt;".toList.toArray
private def patGt : Array Char := "&gt;".toList.toArray
private def patQuot : Array Char := "&quot;".toList.toArray
private def patApos : Array Char := "&apos;".toList.toArray
private def patNumRef : Array Char := "&#".toList.toArray
private def patCommentOpen : Array Char := "<!--".toList.toArray
private def patCommentClose : Array Char := "-->".toList.toArray
private def patCdataOpen : Array Char := "<![CDATA[".toList.toArray
private def patCdataClose : Array Char := "]]>".toList.toArray
private def patPiOpen : Array Char := "<?".toList.toArray
private def patPiClose : Array Char := "?>".toList.toArray
private def patDeclOpen : Array Char := "<!".toList.toArray

private def parseNumericCharRef (cs : Array Char) (pos : Nat) : Option (Char × Nat) := Id.run do
  if !sliceStartsWith cs pos patNumRef then return none
  let bodyStart := pos + 2
  let mut semi? : Option Nat := none
  let maxScan := min cs.size (bodyStart + 16)
  for k in [bodyStart:maxScan] do
    if cs[k]! == ';' then
      semi? := some k
      break
  let some semi := semi? | return none
  if semi == bodyStart then return none
  let first := cs[bodyStart]!
  let mut code : Nat := 0
  if first == 'x' || first == 'X' then
    if bodyStart + 1 == semi then return none
    for k in [bodyStart + 1:semi] do
      let ch := cs[k]!
      let d? : Option Nat :=
        if '0' ≤ ch && ch ≤ '9' then some (ch.toNat - '0'.toNat)
        else if 'a' ≤ ch && ch ≤ 'f' then some (10 + ch.toNat - 'a'.toNat)
        else if 'A' ≤ ch && ch ≤ 'F' then some (10 + ch.toNat - 'A'.toNat)
        else none
      let some d := d? | return none
      code := code * 16 + d
      if code > 0x10FFFF then return none
  else
    for k in [bodyStart:semi] do
      let ch := cs[k]!
      if !('0' ≤ ch && ch ≤ '9') then return none
      code := code * 10 + (ch.toNat - '0'.toNat)
      if code > 0x10FFFF then return none
  -- Enforce Unicode scalar bound BEFORE `toUInt32` (prevents `&#4294967361;` mod-2^32 wrap to 'A'!).
  if code == 0 || code > 0x10FFFF || !UInt32.isValidChar code.toUInt32 then return none
  return some (Char.ofNat code, semi + 1)

/-- Single-pass left-to-right XML entity unescaping (zero double-unescaping:
    `&amp;lt;` decodes to `&lt;`, NEVER `<`!). -/
def unescapeXml (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := Array.emptyWithCapacity cs.size
  let mut i : Nat := 0
  for _ in [:cs.size] do
    if i >= cs.size then break
    if cs[i]! == '&' then
      if sliceStartsWith cs i patAmp then
        out := out.push '&'; i := i + 5
      else if sliceStartsWith cs i patLt then
        out := out.push '<'; i := i + 4
      else if sliceStartsWith cs i patGt then
        out := out.push '>'; i := i + 4
      else if sliceStartsWith cs i patQuot then
        out := out.push '"'; i := i + 6
      else if sliceStartsWith cs i patApos then
        out := out.push '\''; i := i + 6
      else if let some (ch, nextI) := parseNumericCharRef cs i then
        out := out.push ch; i := nextI
      else
        out := out.push '&'; i := i + 1
    else
      out := out.push cs[i]!; i := i + 1
  return String.ofList out.toList

/-- Escape text for XML output (used by the deterministic mock AWS backend). -/
def escapeXml (s : String) : String := Id.run do
  let mut out : Array Char := Array.emptyWithCapacity s.length
  for ch in s.toList do
    match ch with
    | '&' => out := out ++ patAmp
    | '<' => out := out ++ patLt
    | '>' => out := out ++ patGt
    | '"' => out := out ++ patQuot
    | '\'' => out := out ++ patApos
    | c => out := out.push c
  return String.ofList out.toList

/-- Find the closing `>` of a tag starting at `start`, ignoring `>` inside quoted attributes. -/
private def findTagClose (cs : Array Char) (start : Nat) : Option Nat := Id.run do
  let mut quote? : Option Char := none
  for i in [start:cs.size] do
    let ch := cs[i]!
    match quote? with
    | some q => if ch == q then quote? := none
    | none =>
      if ch == '"' || ch == '\'' then quote? := some ch
      else if ch == '>' then return some i
  return none

private def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def sliceStartsWithAsciiCI (cs : Array Char) (pos : Nat) (lowerPat : Array Char) : Bool := Id.run do
  if pos + lowerPat.size > cs.size then return false
  for j in [:lowerPat.size] do
    if asciiLowerChar cs[pos + j]! != lowerPat[j]! then return false
  return true

private def patDoctypeLower : Array Char := "<!doctype".toList.toArray

/-- True iff `xml` contains a forbidden `<!DOCTYPE` declaration (case-insensitive, outside comments/CDATA). -/
def containsDoctype (xml : String) : Bool := Id.run do
  let cs := xml.toList.toArray
  let mut i : Nat := 0
  for _ in [:cs.size + 1] do
    if i >= cs.size then break
    if cs[i]! == '<' then
      if sliceStartsWith cs i patCommentOpen then
        match findSubstrFrom cs (i + 4) patCommentClose with
        | some endIdx => i := endIdx + 3
        | none => return false
      else if sliceStartsWith cs i patCdataOpen then
        match findSubstrFrom cs (i + 9) patCdataClose with
        | some endIdx => i := endIdx + 3
        | none => return false
      else if sliceStartsWithAsciiCI cs i patDoctypeLower then
        return true
      else
        i := i + 1
    else
      i := i + 1
  return false

/-- Skip XML comments (`<!--...-->`), CDATA (`<![CDATA[...]]>`), processing instructions
    (`<?...?>`), or declarations (`<!...>`) starting at `pos`. Fails closed to `cs.size`
    on `<!DOCTYPE` (preventing internal-subset `[...]` breakout!) and unterminated constructs. -/
private def skipNonElement (cs : Array Char) (pos : Nat) : Option Nat :=
  if sliceStartsWith cs pos patCommentOpen then
    some <| match findSubstrFrom cs (pos + 4) patCommentClose with
      | some endIdx => endIdx + 3
      | none => cs.size
  else if sliceStartsWith cs pos patCdataOpen then
    some <| match findSubstrFrom cs (pos + 9) patCdataClose with
      | some endIdx => endIdx + 3
      | none => cs.size
  else if sliceStartsWith cs pos patPiOpen then
    some <| match findSubstrFrom cs (pos + 2) patPiClose with
      | some endIdx => endIdx + 2
      | none => cs.size
  else if sliceStartsWithAsciiCI cs pos patDoctypeLower then
    -- Fail closed on `<!DOCTYPE` (prevents `<!DOCTYPE foo [ <!ENTITY ...> ]>` spoof breakout, P2-10).
    some cs.size
  else if sliceStartsWith cs pos patDeclOpen then
    some <| match findTagClose cs (pos + 2) with
      | some gt => gt + 1
      | none => cs.size
  else
    none

private def isTagTerm (ch : Char) (allowSlash : Bool) : Bool :=
  ch == '>' || ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || (allowSlash && ch == '/')

private def matchesOpenTag (cs : Array Char) (pos : Nat) (tag : Array Char) : Bool :=
  pos + 1 + tag.size < cs.size &&
  cs[pos]! == '<' &&
  sliceStartsWith cs (pos + 1) tag &&
  isTagTerm cs[pos + 1 + tag.size]! true

private def matchesCloseTag (cs : Array Char) (pos : Nat) (tag : Array Char) : Bool :=
  pos + 2 + tag.size < cs.size &&
  cs[pos]! == '<' && cs[pos + 1]! == '/' &&
  sliceStartsWith cs (pos + 2) tag &&
  isTagTerm cs[pos + 2 + tag.size]! false

private def findLtFrom (cs : Array Char) (start : Nat) : Option Nat := Id.run do
  for i in [start:cs.size] do
    if cs[i]! == '<' then return some i
  return none

/-- Extract inner XML strings for every top-level balanced `<tag ...>...</tag>`
    occurrence in `xml`, skipping comments, CDATA, PIs, and declarations. -/
def allTagBodies (xml tag : String) : List String := Id.run do
  if tag.isEmpty then return []
  let cs := xml.toList.toArray
  let tagArr := tag.toList.toArray
  let mut results : Array String := #[]
  let mut i : Nat := 0
  for _ in [:cs.size + 1] do
    if i >= cs.size then break
    let some openStart := findLtFrom cs i | break
    if let some nextI := skipNonElement cs openStart then
      i := nextI
      continue
    if !matchesOpenTag cs openStart tagArr then
      i := match findTagClose cs (openStart + 1) with | some gt => gt + 1 | none => cs.size
      continue
    let some openGt := findTagClose cs (openStart + 1 + tagArr.size) | break
    if openGt > openStart && cs[openGt - 1]! == '/' then
      results := results.push ""
      i := openGt + 1
      continue
    let contentStart := openGt + 1
    let mut depth : Nat := 1
    let mut cursor : Nat := contentStart
    let mut foundEnd? : Option Nat := none
    for _ in [:cs.size + 1] do
      if cursor >= cs.size then break
      let some pos := findLtFrom cs cursor | break
      if let some nextC := skipNonElement cs pos then
        cursor := nextC
        continue
      if matchesCloseTag cs pos tagArr then
        let some closeGt := findTagClose cs (pos + 2 + tagArr.size) | break
        depth := depth - 1
        if depth == 0 then
          foundEnd? := some pos
          i := closeGt + 1
          break
        cursor := closeGt + 1
      else if matchesOpenTag cs pos tagArr then
        let some subGt := findTagClose cs (pos + 1 + tagArr.size) | break
        if cs[subGt - 1]! != '/' then
          depth := depth + 1
        cursor := subGt + 1
      else
        cursor := match findTagClose cs (pos + 1) with | some gt => gt + 1 | none => cs.size
    match foundEnd? with
    | some endIdx => results := results.push (sliceToString cs contentStart endIdx)
    | none => break
  return results.toList

/-- Decode text content inside a raw XML element body: strips comments/PIs, preserves
    CDATA verbatim without entity unescaping, and single-pass unescapes regular text. -/
private def decodeXmlTextContent (raw : String) : String := Id.run do
  let cs := raw.toList.toArray
  let mut out : String := ""
  let mut i : Nat := 0
  for _ in [:cs.size + 1] do
    if i >= cs.size then break
    let some pos := findLtFrom cs i | do
      out := out ++ unescapeXml (sliceToString cs i cs.size)
      break
    if pos > i then
      out := out ++ unescapeXml (sliceToString cs i pos)
    if sliceStartsWith cs pos patCdataOpen then
      match findSubstrFrom cs (pos + 9) patCdataClose with
      | some endIdx =>
          out := out ++ sliceToString cs (pos + 9) endIdx
          i := endIdx + 3
      | none => break
    else if let some nextI := skipNonElement cs pos then
      i := nextI
    else if let some gt := findTagClose cs (pos + 1) then
      out := out ++ sliceToString cs pos (gt + 1)
      i := gt + 1
    else
      break
  return out

/-- Extract raw inner XML of the first occurrence of `<tag>...</tag>`. -/
def firstTagBody (xml tag : String) : Option String :=
  (allTagBodies xml tag).head?

/-- Extract decoded, trimmed text of the first occurrence of `<tag>...</tag>`. -/
def firstTagText (xml tag : String) : Option String :=
  (firstTagBody xml tag).map fun s => (decodeXmlTextContent s).trimAscii.toString

/-- Extract an AWS XML `<Error><Code>...</Code><Message>...</Message></Error>` pair. -/
def parseAwsErrorXml (body : ByteArray) : Option (String × String) := do
  let xml ← String.fromUTF8? body
  let errBlock := (firstTagBody xml "Error").getD xml
  let code ← firstTagText errBlock "Code"
  let msg := (firstTagText errBlock "Message").getD ""
  return (code, msg)

/-- Decode UTF-8 XML bytes fail-closed, rejecting any `<!DOCTYPE` declaration (`P2-10`). -/
def bodyAsXmlStr (body : ByteArray) : Except String String :=
  match String.fromUTF8? body with
  | none => .error "xml: AWS XML body is not valid UTF-8"
  | some s =>
      if containsDoctype s then
        .error "xml: DOCTYPE declaration rejected fail-closed"
      else
        .ok s

end IxDE.Infra.Aws.Xml

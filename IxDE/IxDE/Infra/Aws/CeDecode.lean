/-!
# `IxDE.Infra.Aws.CeDecode` — Zero-Dependency Structural AWS Cost Explorer Adapter

AWS Cost Explorer (`AWSInsightsIndexService.GetCostAndUsage`) only speaks an outer HTTP
JSON wire format. This module parses that outer HTTP response IMMEDIATELY at the transport
boundary using a small, total (zero `partial`, zero `Lean.Data.Json`) structural parser:
- Enforces bounded recursion depth (`MAX_DEPTH = 32`) and zero trailing bytes.
- Rejects **duplicate object keys** fail-closed (closes P1-14!).
- Traverses strictly `ResultsByTime[*].Total.UnblendedCost.{Amount,Unit}`, completely
  ignoring `Groups` and unrelated string values (zero double-counting or substring spoofing!).
- Asserts `Unit == "USD"` fail-closed.
- Exact decimal parsing (`parseUsdDecimalToCents`, zero `Float` rounding drift!) rejecting
  multi-sign (`--0.00`), multi-dot (`-0.0.0`), empty, and non-zero negative amounts.
- Full ASCII control-character escaping in `encodeCostExplorerRequest`.

No JSON ever enters `IxDE` persistence, `E9 1F..23` wire formats, or CLI output!
Standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.Infra.Aws.CeDecode

private inductive CeVal where
  | null
  | bool (b : Bool)
  | num (s : String)
  | str (s : String)
  | arr (xs : List CeVal)
  | obj (kvs : List (String × CeVal))
  deriving Repr

private def isWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0D || b == 0x0A

private def skipWs (bs : ByteArray) (pos : Nat) : Nat := Id.run do
  let mut p := pos
  for _ in [:bs.size - pos] do
    if p < bs.size && isWs (bs.get! p) then
      p := p + 1
    else
      break
  return p

private def parseHex4 (bs : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  if pos + 4 > bs.size then
    throw s!"ce_decode: truncated \\uXXXX escape at byte {pos}"
  let mut acc : Nat := 0
  for i in [:4] do
    let b := bs.get! (pos + i)
    let d? : Option Nat :=
      if b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8 then some (b.toNat - '0'.toNat)
      else if b ≥ 'a'.toNat.toUInt8 && b ≤ 'f'.toNat.toUInt8 then some (10 + b.toNat - 'a'.toNat)
      else if b ≥ 'A'.toNat.toUInt8 && b ≤ 'F'.toNat.toUInt8 then some (10 + b.toNat - 'A'.toNat)
      else none
    let some d := d? | throw s!"ce_decode: invalid hex escape at byte {pos + i}"
    acc := acc * 16 + d
  return (acc, pos + 4)

private def parseStr (bs : ByteArray) (startPos : Nat) : Except String (String × Nat) := do
  if startPos >= bs.size || bs.get! startPos != '"'.toNat.toUInt8 then
    throw s!"ce_decode: expected '\"' at byte {startPos}"
  let mut p := startPos + 1
  let mut out := ByteArray.empty
  let mut closed := false
  for _ in [:bs.size + 1] do
    if p >= bs.size then break
    let b := bs.get! p
    if b == '"'.toNat.toUInt8 then
      p := p + 1
      closed := true
      break
    if b < 0x20 then
      throw s!"ce_decode: unescaped control byte {b} in string at byte {p}"
    if b == '\\'.toNat.toUInt8 then
      p := p + 1
      if p >= bs.size then
        throw s!"ce_decode: unterminated escape at byte {p}"
      let esc := bs.get! p
      p := p + 1
      match esc.toNat with
      | 0x22 => out := out.push 0x22 -- '"'
      | 0x5C => out := out.push 0x5C -- '\\'
      | 0x2F => out := out.push 0x2F -- '/'
      | 0x62 => out := out.push 0x08 -- '\b'
      | 0x66 => out := out.push 0x0C -- '\f'
      | 0x6E => out := out.push 0x0A -- '\n'
      | 0x72 => out := out.push 0x0D -- '\r'
      | 0x74 => out := out.push 0x09 -- '\t'
      | 0x75 => -- 'u'
          let (code, p1) ← parseHex4 bs p
          p := p1
          if 0xD800 ≤ code && code ≤ 0xDBFF then
            if p + 2 > bs.size || bs.get! p != '\\'.toNat.toUInt8 || bs.get! (p + 1) != 'u'.toNat.toUInt8 then
              throw s!"ce_decode: unpaired high UTF-16 surrogate at byte {p}"
            let (low, p2) ← parseHex4 bs (p + 2)
            p := p2
            if !(0xDC00 ≤ low && low ≤ 0xDFFF) then
              throw s!"ce_decode: invalid low UTF-16 surrogate at byte {p}"
            let cp := 0x10000 + ((code - 0xD800) <<< 10) + (low - 0xDC00)
            if !UInt32.isValidChar cp.toUInt32 then
              throw s!"ce_decode: invalid Unicode scalar {cp}"
            out := out ++ (String.singleton (Char.ofNat cp)).toUTF8
          else if 0xDC00 ≤ code && code ≤ 0xDFFF then
            throw s!"ce_decode: unexpected low UTF-16 surrogate at byte {p}"
          else
            if !UInt32.isValidChar code.toUInt32 then
              throw s!"ce_decode: invalid Unicode scalar {code}"
            out := out ++ (String.singleton (Char.ofNat code)).toUTF8
      | _ => throw s!"ce_decode: invalid escape byte {esc} at byte {p - 1}"
    else
      out := out.push b
      p := p + 1
  if !closed then
    throw s!"ce_decode: unterminated string starting at byte {startPos}"
  match String.fromUTF8? out with
  | some s => return (s, p)
  | none => throw s!"ce_decode: invalid UTF-8 in string starting at byte {startPos}"

private def expectLit (bs : ByteArray) (pos : Nat) (lit : String) : Except String Nat := do
  let lb := lit.toUTF8
  if pos + lb.size > bs.size then
    throw s!"ce_decode: truncated literal '{lit}' at byte {pos}"
  for i in [:lb.size] do
    if bs.get! (pos + i) != lb.get! i then
      throw s!"ce_decode: invalid literal '{lit}' at byte {pos}"
  return pos + lb.size

private def isDigitB (b : UInt8) : Bool :=
  b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8

private def parseNum (bs : ByteArray) (startPos : Nat) : Except String (String × Nat) := do
  let mut p := startPos
  if p < bs.size && bs.get! p == '-'.toNat.toUInt8 then
    p := p + 1
  if p >= bs.size then
    throw s!"ce_decode: invalid number at byte {startPos}"
  let first := bs.get! p
  if first == '0'.toNat.toUInt8 then
    p := p + 1
  else if first ≥ '1'.toNat.toUInt8 && first ≤ '9'.toNat.toUInt8 then
    for _ in [:bs.size - p] do
      if p < bs.size && isDigitB (bs.get! p) then p := p + 1 else break
  else
    throw s!"ce_decode: invalid number start at byte {p}"
  if p < bs.size && bs.get! p == '.'.toNat.toUInt8 then
    p := p + 1
    if p >= bs.size || !isDigitB (bs.get! p) then
      throw s!"ce_decode: invalid fraction at byte {p}"
    for _ in [:bs.size - p] do
      if p < bs.size && isDigitB (bs.get! p) then p := p + 1 else break
  if p < bs.size && (bs.get! p == 'e'.toNat.toUInt8 || bs.get! p == 'E'.toNat.toUInt8) then
    p := p + 1
    if p < bs.size && (bs.get! p == '+'.toNat.toUInt8 || bs.get! p == '-'.toNat.toUInt8) then
      p := p + 1
    if p >= bs.size || !isDigitB (bs.get! p) then
      throw s!"ce_decode: invalid exponent at byte {p}"
    for _ in [:bs.size - p] do
      if p < bs.size && isDigitB (bs.get! p) then p := p + 1 else break
  let raw := bs.extract startPos p
  match String.fromUTF8? raw with
  | some s => return (s, p)
  | none => throw s!"ce_decode: invalid UTF-8 number at byte {startPos}"

/-- Total fuel-bounded recursive-descent parser (max nesting depth = `depth`, max items = `fuel`). -/
private def parseValAux (bs : ByteArray) : Nat → Nat → Nat → Except String (CeVal × Nat)
  | 0, _, pos => .error s!"ce_decode: nesting depth limit exceeded at byte {pos}"
  | _, 0, pos => .error s!"ce_decode: token budget exceeded at byte {pos}"
  | depth + 1, fuel + 1, pos0 => do
      let p := skipWs bs pos0
      if p >= bs.size then
        throw s!"ce_decode: unexpected EOF at byte {p}"
      let b := bs.get! p
      if b == '{'.toNat.toUInt8 then
        let p1 := skipWs bs (p + 1)
        if p1 < bs.size && bs.get! p1 == '}'.toNat.toUInt8 then
          return (.obj [], p1 + 1)
        let mut cur := p1
        let mut kvs : List (String × CeVal) := []
        let mut done := false
        for _ in [:fuel + 1] do
          let kPos := skipWs bs cur
          let (k, afterK) ← parseStr bs kPos
          let colonPos := skipWs bs afterK
          if colonPos >= bs.size || bs.get! colonPos != ':'.toNat.toUInt8 then
            throw s!"ce_decode: expected ':' after key '{k}' at byte {colonPos}"
          let (v, afterV) ← parseValAux bs depth fuel (colonPos + 1)
          if kvs.any (fun kv => kv.1 == k) then
            throw s!"ce_decode: duplicate key '{k}' rejected fail-closed"
          kvs := kvs ++ [(k, v)]
          let sepPos := skipWs bs afterV
          if sepPos >= bs.size then
            throw s!"ce_decode: unterminated object at byte {sepPos}"
          let sep := bs.get! sepPos
          if sep == ','.toNat.toUInt8 then
            cur := sepPos + 1
          else if sep == '}'.toNat.toUInt8 then
            cur := sepPos + 1
            done := true
            break
          else
            throw s!"ce_decode: expected ',' or '}}' at byte {sepPos}"
        if !done then
          throw s!"ce_decode: object element limit exceeded at byte {cur}"
        return (.obj kvs, cur)
      else if b == '['.toNat.toUInt8 then
        let p1 := skipWs bs (p + 1)
        if p1 < bs.size && bs.get! p1 == ']'.toNat.toUInt8 then
          return (.arr [], p1 + 1)
        let mut cur := p1
        let mut items : List CeVal := []
        let mut done := false
        for _ in [:fuel + 1] do
          let (v, afterV) ← parseValAux bs depth fuel cur
          items := items ++ [v]
          let sepPos := skipWs bs afterV
          if sepPos >= bs.size then
            throw s!"ce_decode: unterminated array at byte {sepPos}"
          let sep := bs.get! sepPos
          if sep == ','.toNat.toUInt8 then
            cur := sepPos + 1
          else if sep == ']'.toNat.toUInt8 then
            cur := sepPos + 1
            done := true
            break
          else
            throw s!"ce_decode: expected ',' or ']' at byte {sepPos}"
        if !done then
          throw s!"ce_decode: array element limit exceeded at byte {cur}"
        return (.arr items, cur)
      else if b == '"'.toNat.toUInt8 then
        let (s, nextP) ← parseStr bs p
        return (.str s, nextP)
      else if b == 't'.toNat.toUInt8 then
        let nextP ← expectLit bs p "true"
        return (.bool true, nextP)
      else if b == 'f'.toNat.toUInt8 then
        let nextP ← expectLit bs p "false"
        return (.bool false, nextP)
      else if b == 'n'.toNat.toUInt8 then
        let nextP ← expectLit bs p "null"
        return (.null, nextP)
      else if b == '-'.toNat.toUInt8 || isDigitB b then
        let (s, nextP) ← parseNum bs p
        return (.num s, nextP)
      else
        throw s!"ce_decode: unexpected byte {b} at byte {p}"

private def parseRoot (bs : ByteArray) : Except String CeVal := do
  let (v, endPos) ← parseValAux bs 32 (bs.size + 1) 0
  let tail := skipWs bs endPos
  if tail != bs.size then
    throw s!"ce_decode: unexpected trailing data at byte {tail}"
  return v

private def lookupObj (kvs : List (String × CeVal)) (key : String) : Option CeVal :=
  (kvs.find? (fun kv => kv.1 == key)).map Prod.snd

/-- Parse a non-negative USD decimal string (e.g. `"12.345"`, `"0"`, `"100.5"`, or
    strictly-zero `"-0.00"`) into exact integer USD cents (`UInt64`), rounding half-up
    on the 3rd decimal digit. Rejects multi-sign, multi-dot, empty, and non-zero negative
    amounts fail-closed! -/
def parseUsdDecimalToCents (raw : String) : Except String UInt64 := do
  let s := raw.trimAscii.toString
  if s.isEmpty then
    throw "ce_decode: empty USD decimal"
  let (isNeg, mag) :=
    if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  if mag.isEmpty || mag.startsWith "-" || mag.startsWith "+" then
    throw s!"ce_decode: invalid sign in USD decimal: {s}"
  let parts := mag.splitOn "."
  let (wholeStr, fracStr) ← match parts with
    | [w] => pure (w, "")
    | [w, f] =>
        if w.isEmpty || f.isEmpty then
          throw s!"ce_decode: malformed decimal point in USD amount: {s}"
        else
          pure (w, f)
    | _ => throw s!"ce_decode: multiple decimal points in USD amount: {s}"
  let wholeBs := wholeStr.toUTF8
  let fracBs := fracStr.toUTF8
  let allAsciiDigits (bs : ByteArray) : Bool := Id.run do
    for i in [:bs.size] do
      if !isDigitB (bs.get! i) then return false
    return true
  if !allAsciiDigits wholeBs || !allAsciiDigits fracBs then
    throw s!"ce_decode: non-digit character in USD decimal: {s}"
  if isNeg then
    let allZero (bs : ByteArray) : Bool := Id.run do
      for i in [:bs.size] do
        if bs.get! i != '0'.toNat.toUInt8 then return false
      return true
    if allZero wholeBs && allZero fracBs then
      return 0
    throw s!"ce_decode: negative CostExplorer Amount rejected fail-closed: {s}"
  let mut whole : Nat := 0
  for i in [:wholeBs.size] do
    whole := whole * 10 + ((wholeBs.get! i).toNat - '0'.toNat)
  let d1 : Nat := if fracBs.size > 0 then (fracBs.get! 0).toNat - '0'.toNat else 0
  let d2 : Nat := if fracBs.size > 1 then (fracBs.get! 1).toNat - '0'.toNat else 0
  let d3 : Nat := if fracBs.size > 2 then (fracBs.get! 2).toNat - '0'.toNat else 0
  let roundUp : Nat := if d3 >= 5 then 1 else 0
  let centsNat : Nat := whole * 100 + d1 * 10 + d2 + roundUp
  if centsNat >= UInt64.size then
    throw s!"ce_decode: cents exceed UInt64: {s}"
  return UInt64.ofNat centsNat

private def isLeapYearNat (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

private def daysInMonthNat (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYearNat y then 29 else 28
  | _ => 0

/-- Strictly validate an ISO-8601 calendar date string `YYYY-MM-DD` (`P2-10`). -/
def validateIsoDate (s : String) : Except String Unit := do
  let bs := s.toUTF8
  if bs.size != 10 then
    throw s!"ce_decode: invalid YYYY-MM-DD date '{s}'"
  if bs.get! 4 != '-'.toNat.toUInt8 || bs.get! 7 != '-'.toNat.toUInt8 then
    throw s!"ce_decode: invalid YYYY-MM-DD separator in '{s}'"
  for idx in [0, 1, 2, 3, 5, 6, 8, 9] do
    if !isDigitB (bs.get! idx) then
      throw s!"ce_decode: non-digit in YYYY-MM-DD date '{s}'"
  let d (i : Nat) : Nat := (bs.get! i).toNat - '0'.toNat
  let year := d 0 * 1000 + d 1 * 100 + d 2 * 10 + d 3
  let month := d 5 * 10 + d 6
  let day := d 8 * 10 + d 9
  if year < 1970 || month < 1 || month > 12 || day < 1 || day > daysInMonthNat year month then
    throw s!"ce_decode: out-of-range calendar date '{s}'"
  pure ()

/-- Structurally decode `ResultsByTime[*].Total.UnblendedCost.{Amount,Unit}` from an
    AWS Cost Explorer `GetCostAndUsage` HTTP response:
    - Rejects malformed JSON, duplicate object keys, non-`"USD"` units, malformed
      `TimePeriod` dates, and duplicate `TimePeriod` intervals (`P2-10`).
    - Ignores `Groups` entries and unrelated strings (zero double-counting or spoofing!).
    - Sums into exact integer USD cents (`UInt64`, checked against overflow). -/
def decodeCostExplorerTotalCents (body : ByteArray) : Except String UInt64 := do
  let some _ := String.fromUTF8? body
    | throw "ce_decode: response is not valid UTF-8"
  let root ← parseRoot body
  let .obj rootObj := root
    | throw "ce_decode: expected AWS CostExplorer response object"
  let some (.arr results) := lookupObj rootObj "ResultsByTime"
    | throw "ce_decode: missing ResultsByTime array in CostExplorer response"
  if results.isEmpty then
    throw "ce_decode: empty ResultsByTime array in CostExplorer response"
  let mut totalNat : Nat := 0
  let mut idx : Nat := 0
  let mut seenPeriods : List (String × String) := []
  for period in results do
    let .obj periodObj := period
      | throw s!"ce_decode: ResultsByTime[{idx}] must be an object"
    -- Deduplicate & validate `TimePeriod` whenever present (prevents double-counting duplicate periods, P2-10!).
    if let some tpVal := lookupObj periodObj "TimePeriod" then
      let .obj tpObj := tpVal
        | throw s!"ce_decode: ResultsByTime[{idx}].TimePeriod must be an object"
      let some (.str startStr) := lookupObj tpObj "Start"
        | throw s!"ce_decode: ResultsByTime[{idx}].TimePeriod missing Start string"
      let some (.str endStr) := lookupObj tpObj "End"
        | throw s!"ce_decode: ResultsByTime[{idx}].TimePeriod missing End string"
      validateIsoDate startStr
      validateIsoDate endStr
      if startStr > endStr then
        throw s!"ce_decode: ResultsByTime[{idx}].TimePeriod Start '{startStr}' > End '{endStr}'"
      if seenPeriods.contains (startStr, endStr) then
        throw s!"ce_decode: duplicate TimePeriod ({startStr}..{endStr}) rejected fail-closed"
      seenPeriods := (startStr, endStr) :: seenPeriods
    let some (.obj totalObj) := lookupObj periodObj "Total"
      | throw s!"ce_decode: ResultsByTime[{idx}] missing Total object"
    let some (.obj metricObj) := lookupObj totalObj "UnblendedCost"
      | throw s!"ce_decode: ResultsByTime[{idx}].Total missing UnblendedCost object"
    let some (.str unit) := lookupObj metricObj "Unit"
      | throw s!"ce_decode: ResultsByTime[{idx}].Total.UnblendedCost missing Unit string"
    if unit != "USD" then
      throw s!"ce_decode: ResultsByTime[{idx}].Total.UnblendedCost has non-USD unit '{unit}'"
    let some (.str amountStr) := lookupObj metricObj "Amount"
      | throw s!"ce_decode: ResultsByTime[{idx}].Total.UnblendedCost missing Amount string"
    let cents ← parseUsdDecimalToCents amountStr
    totalNat := totalNat + cents.toNat
    if totalNat >= UInt64.size then
      throw "ce_decode: total cents exceed UInt64"
    idx := idx + 1
  return UInt64.ofNat totalNat

private def hexDigitLowerNat (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

private def escapeCeJsonStr (s : String) : String := Id.run do
  let mut out : Array Char := Array.emptyWithCapacity s.length
  for ch in s.toList do
    match ch with
    | '"' => out := out ++ #['\\', '"']
    | '\\' => out := out ++ #['\\', '\\']
    | '\n' => out := out ++ #['\\', 'n']
    | '\r' => out := out ++ #['\\', 'r']
    | '\t' => out := out ++ #['\\', 't']
    | c =>
        let n := c.toNat
        if n == 0x08 then out := out ++ #['\\', 'b']
        else if n == 0x0C then out := out ++ #['\\', 'f']
        else if n < 0x20 then
          out := out ++ #['\\', 'u', '0', '0', hexDigitLowerNat (n >>> 4), hexDigitLowerNat (n &&& 0x0F)]
        else
          out := out.push c
  return String.ofList out.toList

/-- Format an outer AWS CostExplorer request payload strictly at the HTTP wire boundary,
    escaping all JSON metacharacters and ASCII control characters (`< 0x20`). -/
def encodeCostExplorerRequest (leaseId startDate endDate : String) : ByteArray :=
  let body :=
    "{\"TimePeriod\":{\"Start\":\"" ++ escapeCeJsonStr startDate ++
    "\",\"End\":\"" ++ escapeCeJsonStr endDate ++
    "\"},\"Granularity\":\"DAILY\",\"Metrics\":[\"UnblendedCost\"],\"Filter\":{\"And\":[{\"Tags\":{\"Key\":\"ixde:ManagedBy\",\"Values\":[\"ixde\"]}},{\"Tags\":{\"Key\":\"ixde:LeaseId\",\"Values\":[\"" ++
    escapeCeJsonStr leaseId ++ "\"]}}]}}"
  body.toUTF8

/-- Validated CostExplorer request encoder enforcing strict `YYYY-MM-DD` date syntax
    and `startDate ≤ endDate` (`P2-10`). -/
def encodeCostExplorerRequestChecked (leaseId startDate endDate : String) :
    Except String ByteArray := do
  validateIsoDate startDate
  validateIsoDate endDate
  if startDate > endDate then
    throw s!"ce_decode: startDate '{startDate}' must be <= endDate '{endDate}'"
  return encodeCostExplorerRequest leaseId startDate endDate

end IxDE.Infra.Aws.CeDecode

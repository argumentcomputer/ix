/-! Benchmark `json-utf8` (R3 Parser + R6 Text/UTF-8 + OCaml `yojson` / Lean 4 `parser` + M1 `wc` core).

Generates a deterministic JSON byte buffer of `n` structured records containing
nested objects, arrays, numbers, booleans, nulls, escaped strings, and multi-byte
UTF-8 (`é`, `€`), then runs:
  1. Single-pass RFC 3629 UTF-8 validation + `wc`-style line/codepoint counting;
  2. Pure total recursive-descent JSON lexer & parser computing a structural hash. -/

namespace JsonUtf8Bench

def pushAscii (buf : ByteArray) (bs : Array UInt8) : ByteArray := Id.run do
  let mut out := buf
  for i in [0:bs.size] do
    out := out.push bs[i]!
  return out

def pushDecAux : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | fuel + 1, v, acc =>
    let d := (v % 10 + 48).toUInt8
    let q := v / 10
    if q == 0 then acc.push d
    else pushDecAux fuel q (acc.push d)

def pushDec (buf : ByteArray) (v : Nat) : ByteArray := Id.run do
  let rev := pushDecAux 20 v (Array.emptyWithCapacity 12)
  let mut out := buf
  let m := rev.size
  for j in [0:m] do
    out := out.push rev[m - 1 - j]!
  return out

-- Pre-encoded static byte fragments (ASCII/UTF-8)
-- {"id":
def fragId : Array UInt8 := #[123, 34, 105, 100, 34, 58]
-- ,"ok":true
def fragOkTrue : Array UInt8 := #[44, 34, 111, 107, 34, 58, 116, 114, 117, 101]
-- ,"ok":false
def fragOkFalse : Array UInt8 := #[44, 34, 111, 107, 34, 58, 102, 97, 108, 115, 101]
-- ,"tag":"k
def fragTag : Array UInt8 := #[44, 34, 116, 97, 103, 34, 58, 34, 107]
-- _é€  (0x5F, 0xC3, 0xA9, 0xE2, 0x82, 0xAC)
def fragUtf8 : Array UInt8 := #[95, 0xc3, 0xa9, 0xe2, 0x82, 0xac]
-- ","vals":[
def fragVals : Array UInt8 := #[34, 44, 34, 118, 97, 108, 115, 34, 58, 91]
-- ],"meta":{"k":
def fragMeta : Array UInt8 := #[93, 44, 34, 109, 101, 116, 97, 34, 58, 123, 34, 107, 34, 58]
-- ,"z":null}}\n
def fragEnd : Array UInt8 := #[44, 34, 122, 34, 58, 110, 117, 108, 108, 125, 125, 10]

def mkJsonBuf (n : Nat) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (n * 112 + 8)
  buf := buf.push 91 -- '['
  for i in [0:n] do
    if i > 0 then
      buf := buf.push 44 -- ','
    buf := pushAscii buf fragId
    buf := pushDec buf (i + 1000)
    if i % 2 == 0 then
      buf := pushAscii buf fragOkTrue
    else
      buf := pushAscii buf fragOkFalse
    buf := pushAscii buf fragTag
    buf := pushDec buf (i % 997)
    buf := pushAscii buf fragUtf8
    if i % 3 == 0 then
      buf := buf.push 92 -- '\\'
      buf := buf.push 34 -- '"'
    buf := pushAscii buf fragVals
    buf := pushDec buf ((i * 17 + 3) % 10000)
    buf := buf.push 44
    buf := pushDec buf ((i * 31 + 7) % 10000)
    buf := buf.push 44
    buf := pushDec buf ((i * 53 + 11) % 10000)
    buf := pushAscii buf fragMeta
    buf := pushDec buf ((i * 7 + 1) % 500)
    buf := pushAscii buf fragEnd
  buf := buf.push 93 -- ']'
  buf := buf.push 10 -- '\n'
  return buf

@[inline] def isCont (b : UInt8) : Bool :=
  (b &&& 0xc0) == 0x80

def scanUtf8Aux (buf : ByteArray) (sz : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, lines, cps => (0, lines, cps)
  | fuel + 1, i, lines, cps =>
    if i >= sz then (1, lines, cps)
    else
      let b0 := buf[i]!
      if b0 < 0x80 then
        let lines' := if b0 == 10 then lines + 1 else lines
        scanUtf8Aux buf sz fuel (i + 1) lines' (cps + 1)
      else if b0 >= 0xc2 && b0 <= 0xdf then
        if i + 1 < sz && isCont buf[i + 1]! then
          scanUtf8Aux buf sz fuel (i + 2) lines (cps + 1)
        else (0, lines, cps)
      else if b0 >= 0xe0 && b0 <= 0xef then
        if i + 2 < sz then
          let b1 := buf[i + 1]!
          let b2 := buf[i + 2]!
          let ok1 :=
            if b0 == 0xe0 then b1 >= 0xa0 && b1 <= 0xbf
            else if b0 == 0xed then b1 >= 0x80 && b1 <= 0x9f
            else isCont b1
          if ok1 && isCont b2 then
            scanUtf8Aux buf sz fuel (i + 3) lines (cps + 1)
          else (0, lines, cps)
        else (0, lines, cps)
      else if b0 >= 0xf0 && b0 <= 0xf4 then
        if i + 3 < sz then
          let b1 := buf[i + 1]!
          let b2 := buf[i + 2]!
          let b3 := buf[i + 3]!
          let ok1 :=
            if b0 == 0xf0 then b1 >= 0x90 && b1 <= 0xbf
            else if b0 == 0xf4 then b1 >= 0x80 && b1 <= 0x8f
            else isCont b1
          if ok1 && isCont b2 && isCont b3 then
            scanUtf8Aux buf sz fuel (i + 4) lines (cps + 1)
          else (0, lines, cps)
        else (0, lines, cps)
      else (0, lines, cps)

def skipWs (buf : ByteArray) (sz : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | fuel + 1, pos =>
    if pos >= sz then pos
    else
      let b := buf[pos]!
      if b == 32 || b == 10 || b == 13 || b == 9 then
        skipWs buf sz fuel (pos + 1)
      else pos

def parseStringAux (buf : ByteArray) (sz : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, pos, h => (pos, h)
  | fuel + 1, pos, h =>
    if pos >= sz then (pos, h)
    else
      let b := buf[pos]!
      if b == 34 then (pos + 1, h) -- '"'
      else if b == 92 then -- '\\'
        if pos + 1 < sz then
          let b2 := buf[pos + 1]!.toNat
          parseStringAux buf sz fuel (pos + 2) ((h * 31 + b2 + 1) % 1000000007)
        else (sz, h)
      else
        parseStringAux buf sz fuel (pos + 1) ((h * 31 + b.toNat) % 1000000007)

def parseNumAux (buf : ByteArray) (sz : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, pos, acc => (pos, acc)
  | fuel + 1, pos, acc =>
    if pos >= sz then (pos, acc)
    else
      let b := buf[pos]!
      if b >= 48 && b <= 57 then
        let acc' := (acc * 10 + (b.toNat - 48)) % 1000000007
        parseNumAux buf sz fuel (pos + 1) acc'
      else (pos, acc)

mutual
def parseValue (buf : ByteArray) (sz : Nat) : Nat → Nat → Nat × Nat
  | 0, pos => (pos, 999999)
  | fuel + 1, pos =>
    let p := skipWs buf sz (fuel + 1) pos
    if p >= sz then (p, 999998)
    else
      let b := buf[p]!
      if b == 123 then -- '{'
        let p1 := skipWs buf sz fuel (p + 1)
        if p1 < sz && buf[p1]! == 125 then (p1 + 1, 7)
        else parseObjRest buf sz fuel p1 7
      else if b == 91 then -- '['
        let p1 := skipWs buf sz fuel (p + 1)
        if p1 < sz && buf[p1]! == 93 then (p1 + 1, 11)
        else parseArrRest buf sz fuel p1 11
      else if b == 34 then -- '"'
        parseStringAux buf sz (fuel + 1) (p + 1) 13
      else if b == 116 then (p + 4, 17) -- true
      else if b == 102 then (p + 5, 19) -- false
      else if b == 110 then (p + 4, 23) -- null
      else if b >= 48 && b <= 57 then
        parseNumAux buf sz (fuel + 1) p 0
      else (p + 1, 999997)

def parseObjRest (buf : ByteArray) (sz : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, pos, acc => (pos, acc)
  | fuel + 1, pos, acc =>
    let p := skipWs buf sz (fuel + 1) pos
    if p >= sz || buf[p]! != 34 then (p, 999996)
    else
      let (p1, kh) := parseStringAux buf sz (fuel + 1) (p + 1) 13
      let p2 := skipWs buf sz (fuel + 1) p1
      if p2 >= sz || buf[p2]! != 58 then (p2, 999995) -- ':'
      else
        let (p3, vh) := parseValue buf sz fuel (p2 + 1)
        let acc' := (acc * 131 + kh * 7 + vh + 3) % 1000000007
        let p4 := skipWs buf sz (fuel + 1) p3
        if p4 < sz && buf[p4]! == 44 then -- ','
          parseObjRest buf sz fuel (p4 + 1) acc'
        else if p4 < sz && buf[p4]! == 125 then -- '}'
          (p4 + 1, acc')
        else (p4, 999994)

def parseArrRest (buf : ByteArray) (sz : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, pos, acc => (pos, acc)
  | fuel + 1, pos, acc =>
    let (p1, vh) := parseValue buf sz fuel pos
    let acc' := (acc * 131 + vh + 5) % 1000000007
    let p2 := skipWs buf sz (fuel + 1) p1
    if p2 < sz && buf[p2]! == 44 then -- ','
      parseArrRest buf sz fuel (p2 + 1) acc'
    else if p2 < sz && buf[p2]! == 93 then -- ']'
      (p2 + 1, acc')
    else (p2, 999993)
end

def runJsonUtf8 (n : Nat) : Nat :=
  let buf := mkJsonBuf n
  let sz := buf.size
  let (valid, lines, cps) := scanUtf8Aux buf sz (sz + 1) 0 0 0
  let (endPos, jh) := parseValue buf sz (sz * 3 + 100) 0
  let endOk := if endPos + 1 >= sz then 1 else 0
  let combined := (lines + cps + jh) % 1000000007
  (valid * 2 + endOk) * 1000000007 + combined

end JsonUtf8Bench

def entry (n : Nat) : Nat := JsonUtf8Bench.runJsonUtf8 n

def main : List String → IO UInt32
  | [s] =>
    match s.toNat? with
    | some n => do
      IO.println (entry n)
      pure 0
    | none => do
      IO.eprintln "usage: json-utf8 N"
      pure 1
  | _ => do
    IO.eprintln "usage: json-utf8 N"
    pure 1

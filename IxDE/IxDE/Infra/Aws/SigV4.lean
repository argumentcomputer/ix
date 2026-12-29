import IxDE.AgentM.Wire
import IxDE.Infra.Spec

/-!
# `IxDE.Infra.Aws.SigV4` — Pure-Lean SHA-256, HMAC-SHA256, Base64, UTC & AWS SigV4

Zero external crypto FFI, zero `partial`, zero `unsafe`, zero JSON:
- FIPS 180-4 SHA-256 (`sha256`, `sha256Hex`, `sha256Base64`)
- RFC 2104 HMAC-SHA256 (`hmacSha256`) + constant-time byte comparison (`constantTimeEq`)
- Howard Hinnant civil UTC calendar formatting & strict range-checked `parseAmzDate`
- Redacted `AwsCredentials` (`Repr` never leaks secret key or session token)
- RFC 3986 `awsUriEncode`, `canonicalUri`, `canonicalQueryString`
- AWS SigV4 request signing (`signRequest`) & cryptographic verification (`verifyRequestSignature`,
  enforcing `host`, `x-amz-date`, `x-amz-content-sha256`, `x-amz-security-token`, and
  no duplicate `SignedHeaders`).

Standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.Infra.Aws

open IxDE.AgentM.Wire

/-! ## 1. Pure-Lean FIPS 180-4 SHA-256, RFC 2104 HMAC-SHA256 & Base64 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def readBeU32 (bs : ByteArray) (off : Nat) : UInt32 :=
  ((bs.get! off).toUInt32 <<< 24) |||
  ((bs.get! (off + 1)).toUInt32 <<< 16) |||
  ((bs.get! (off + 2)).toUInt32 <<< 8) |||
  (bs.get! (off + 3)).toUInt32

private def pushBeU32 (out : ByteArray) (w : UInt32) : ByteArray :=
  out
    |>.push ((w >>> 24) &&& 0xFF).toUInt8
    |>.push ((w >>> 16) &&& 0xFF).toUInt8
    |>.push ((w >>> 8) &&& 0xFF).toUInt8
    |>.push (w &&& 0xFF).toUInt8

private def pushBeU64 (out : ByteArray) (w : UInt64) : ByteArray :=
  let hi : UInt32 := ((w >>> 32) &&& 0xFFFFFFFF).toUInt32
  let lo : UInt32 := (w &&& 0xFFFFFFFF).toUInt32
  pushBeU32 (pushBeU32 out hi) lo

/-- Pure-Lean FIPS 180-4 SHA-256 returning an exact 32-byte `ByteArray`. -/
def sha256 (data : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := UInt64.ofNat (data.size * 8)
  let padZeros : Nat := (56 + 64 - ((data.size + 1) % 64)) % 64
  let mut padded := ByteArray.emptyWithCapacity (data.size + 1 + padZeros + 8)
  padded := padded ++ data
  padded := padded.push 0x80
  for _ in [:padZeros] do
    padded := padded.push 0x00
  padded := pushBeU64 padded bitLen

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := padded.size / 64
  for blk in [:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      w := w.set! i (readBeU32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7

    for i in [:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  let mut out := ByteArray.emptyWithCapacity 32
  out := pushBeU32 out h0
  out := pushBeU32 out h1
  out := pushBeU32 out h2
  out := pushBeU32 out h3
  out := pushBeU32 out h4
  out := pushBeU32 out h5
  out := pushBeU32 out h6
  out := pushBeU32 out h7
  return out

private def hexDigitLower (n : UInt8) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n.toNat)
  else Char.ofNat ('a'.toNat + (n.toNat - 10))

private def hexDigitUpper (n : UInt8) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n.toNat)
  else Char.ofNat ('A'.toNat + (n.toNat - 10))

/-- Lowercase hex string encoding for arbitrary `ByteArray`. -/
def bytesToHexLower (bs : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.emptyWithCapacity (bs.size * 2)
  for i in [:bs.size] do
    let b := bs.get! i
    chars := chars.push (hexDigitLower (b >>> 4))
    chars := chars.push (hexDigitLower (b &&& 0x0F))
  return String.ofList chars.toList

/-- Lowercase 64-char hex SHA-256 digest. -/
def sha256Hex (data : ByteArray) : String :=
  bytesToHexLower (sha256 data)

private def base64Alphabet : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

/-- Standard RFC 4648 Base64 encoding (used for S3 `x-amz-checksum-sha256`). -/
def base64Encode (bs : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.emptyWithCapacity (((bs.size + 2) / 3) * 4)
  let fullChunks := bs.size / 3
  for c in [:fullChunks] do
    let i := c * 3
    let b0 := (bs.get! i).toNat
    let b1 := (bs.get! (i + 1)).toNat
    let b2 := (bs.get! (i + 2)).toNat
    chars := chars.push base64Alphabet[b0 >>> 2]!
    chars := chars.push base64Alphabet[((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)]!
    chars := chars.push base64Alphabet[((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)]!
    chars := chars.push base64Alphabet[b2 &&& 0x3F]!
  let rem := bs.size % 3
  let tail := fullChunks * 3
  if rem == 1 then
    let b0 := (bs.get! tail).toNat
    chars := chars.push base64Alphabet[b0 >>> 2]!
    chars := chars.push base64Alphabet[(b0 &&& 0x03) <<< 4]!
    chars := chars.push '='
    chars := chars.push '='
  else if rem == 2 then
    let b0 := (bs.get! tail).toNat
    let b1 := (bs.get! (tail + 1)).toNat
    chars := chars.push base64Alphabet[b0 >>> 2]!
    chars := chars.push base64Alphabet[((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)]!
    chars := chars.push base64Alphabet[(b1 &&& 0x0F) <<< 2]!
    chars := chars.push '='
  return String.ofList chars.toList

/-- Standard Base64-encoded SHA-256 digest (required by S3 `x-amz-checksum-sha256`). -/
def sha256Base64 (data : ByteArray) : String :=
  base64Encode (sha256 data)

/-- Pure-Lean RFC 2104 HMAC-SHA256 returning an exact 32-byte `ByteArray`. -/
def hmacSha256 (key data : ByteArray) : ByteArray := Id.run do
  let keyNorm := if key.size > 64 then sha256 key else key
  let mut ipad := ByteArray.emptyWithCapacity (64 + data.size)
  let mut opad := ByteArray.emptyWithCapacity (64 + 32)
  for i in [:64] do
    let kb : UInt8 := if i < keyNorm.size then keyNorm.get! i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5C)
  let innerDigest := sha256 (ipad ++ data)
  return sha256 (opad ++ innerDigest)

/-- Constant-time byte comparison (XOR accumulator across equal-length buffers). -/
def constantTimeEq (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then
    return false
  let mut diff : UInt8 := 0
  for i in [:a.size] do
    diff := diff ||| (a.get! i ^^^ b.get! i)
  return diff == 0

/-! ## 2. Credentials (Redacted `Repr`) & UTC Calendar Timestamps -/

/-- AWS IAM / STS credentials. `Repr` always redacts secrets so they never leak to logs. -/
structure AwsCredentials where
  accessKeyId     : String
  secretAccessKey : String
  sessionToken?   : Option String := none
  deriving BEq, DecidableEq, Inhabited

instance : Repr AwsCredentials where
  reprPrec c _ :=
    let tokStr := match c.sessionToken? with | some _ => "some \"<redacted>\"" | none => "none"
    s!"AwsCredentials(accessKeyId := {repr c.accessKeyId}, secretAccessKey := \"<redacted>\", sessionToken? := {tokStr})"

/-- UTC calendar timestamp derived purely from Unix epoch seconds (Howard Hinnant algorithm). -/
structure UtcTimestamp where
  year   : Int
  month  : Nat
  day    : Nat
  hour   : Nat
  minute : Nat
  second : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

namespace UtcTimestamp

private def padNat (width n : Nat) : String :=
  let s := toString n
  if s.length >= width then s
  else String.ofList (List.replicate (width - s.length) '0') ++ s

private def padYear (y : Int) : String :=
  if y < 0 then s!"-{padNat 4 y.natAbs}" else padNat 4 y.toNat

/-- True iff `year` is a Gregorian leap year. -/
def isLeapYear (year : Int) : Bool :=
  (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0)

/-- Exact number of days in `(year, month)`. Returns `0` for invalid months. -/
def daysInMonth (year : Int) (month : Nat) : Nat :=
  match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear year then 29 else 28
  | _ => 0

/-- Convert Unix epoch seconds (`>= 0`) into civil UTC date/time. -/
def fromUnixSecs (epochSecs : UInt64) : UtcTimestamp :=
  let totalSec : Nat := epochSecs.toNat
  let days : Int := Int.ofNat (totalSec / 86400)
  let secsOfDay : Nat := totalSec % 86400
  let hour : Nat := secsOfDay / 3600
  let minute : Nat := (secsOfDay % 3600) / 60
  let second : Nat := secsOfDay % 60
  -- Howard Hinnant `civil_from_days` (days since 1970-01-01).
  let z : Int := days + 719468
  let era : Int := (if z ≥ 0 then z else z - 146096) / 146097
  let doe : Nat := (z - era * 146097).toNat
  let yoe : Nat := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y : Int := Int.ofNat yoe + era * 400
  let doy : Nat := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp : Nat := (5 * doy + 2) / 153
  let d : Nat := doy - (153 * mp + 2) / 5 + 1
  let m : Nat := if mp < 10 then mp + 3 else mp - 9
  let year : Int := y + (if m ≤ 2 then 1 else 0)
  { year, month := m, day := d, hour, minute, second }

/-- AWS SigV4 `x-amz-date` format: `YYYYMMDDTHHMMSSZ`. -/
def amzDate (t : UtcTimestamp) : String :=
  s!"{padYear t.year}{padNat 2 t.month}{padNat 2 t.day}T{padNat 2 t.hour}{padNat 2 t.minute}{padNat 2 t.second}Z"

/-- AWS SigV4 credential-scope date stamp: `YYYYMMDD`. -/
def dateStamp (t : UtcTimestamp) : String :=
  s!"{padYear t.year}{padNat 2 t.month}{padNat 2 t.day}"

/-- RFC 3339 UTC timestamp: `YYYY-MM-DDTHH:MM:SSZ` (used for `ixde:ExpiresAt` & EC2 `EndDate`). -/
def rfc3339 (t : UtcTimestamp) : String :=
  s!"{padYear t.year}-{padNat 2 t.month}-{padNat 2 t.day}T{padNat 2 t.hour}:{padNat 2 t.minute}:{padNat 2 t.second}Z"

private def parseAsciiDigits (bs : ByteArray) (start len : Nat) : Option Nat := Id.run do
  if start + len > bs.size || len == 0 then
    return none
  let mut acc : Nat := 0
  for i in [:len] do
    let b := bs.get! (start + i)
    if b < '0'.toNat.toUInt8 || b > '9'.toNat.toUInt8 then
      return none
    acc := acc * 10 + (b.toNat - '0'.toNat)
  return some acc

/-- Strictly parse & calendar-validate an `x-amz-date` string (`YYYYMMDDTHHMMSSZ`).
    Enforces exact ASCII length 16, valid month `1..12`, valid day for `(year, month)`
    including leap years, and valid `hour/minute/second` bounds! -/
def parseAmzDate (s : String) : Except String UtcTimestamp := do
  let bs := s.toUTF8
  if bs.size != 16 || bs.get! 8 != 'T'.toNat.toUInt8 || bs.get! 15 != 'Z'.toNat.toUInt8 then
    throw s!"sigv4: invalid x-amz-date format: {s}"
  let some yearNat := parseAsciiDigits bs 0 4 | throw s!"sigv4: invalid year in x-amz-date: {s}"
  let some month := parseAsciiDigits bs 4 2 | throw s!"sigv4: invalid month in x-amz-date: {s}"
  let some day := parseAsciiDigits bs 6 2 | throw s!"sigv4: invalid day in x-amz-date: {s}"
  let some hour := parseAsciiDigits bs 9 2 | throw s!"sigv4: invalid hour in x-amz-date: {s}"
  let some minute := parseAsciiDigits bs 11 2 | throw s!"sigv4: invalid minute in x-amz-date: {s}"
  let some second := parseAsciiDigits bs 13 2 | throw s!"sigv4: invalid second in x-amz-date: {s}"
  let year : Int := Int.ofNat yearNat
  let maxDay := daysInMonth year month
  if month < 1 || month > 12 || day < 1 || day > maxDay || hour > 23 || minute > 59 || second > 59 then
    throw s!"sigv4: out-of-range calendar timestamp in x-amz-date: {s}"
  return { year, month, day, hour, minute, second }

end UtcTimestamp

/-! ## 3. HTTP Types & SigV4 Canonicalization / Signing / Verification -/

inductive HttpMethod where
  | get
  | post
  | put
  | head
  | delete
  deriving BEq, DecidableEq, Repr, Inhabited

def HttpMethod.asStr : HttpMethod → String
  | .get => "GET"
  | .post => "POST"
  | .put => "PUT"
  | .head => "HEAD"
  | .delete => "DELETE"

def HttpMethod.parse : String → Except String HttpMethod
  | "GET" => .ok .get
  | "POST" => .ok .post
  | "PUT" => .ok .put
  | "HEAD" => .ok .head
  | "DELETE" => .ok .delete
  | other => .error s!"transport: unsupported HTTP method {other}"

inductive HttpScheme where
  | http
  | https
  deriving BEq, DecidableEq, Repr, Inhabited

def HttpScheme.defaultPort : HttpScheme → UInt16
  | .http => 80
  | .https => 443

def HttpScheme.asStr : HttpScheme → String
  | .http => "http"
  | .https => "https"

/-- Minimal HTTP request sent through `AwsTransport`. -/
structure HttpRequest where
  method  : HttpMethod
  scheme  : HttpScheme
  host    : String
  port?   : Option UInt16 := none
  path    : String := "/"
  query   : List (String × String) := []
  headers : List (String × String) := []
  body    : ByteArray := ByteArray.empty
  deriving BEq, Repr, Inhabited

/-- Minimal HTTP response returned by `AwsTransport`. -/
structure HttpResponse where
  status  : Nat
  headers : List (String × String) := []
  body    : ByteArray := ByteArray.empty
  deriving BEq, Repr, Inhabited

def asciiLowerStr (s : String) : String :=
  String.ofList <| s.toList.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def eqIgnoreAsciiCase (a b : String) : Bool :=
  asciiLowerStr a == asciiLowerStr b

namespace HttpRequest

def effectivePort (req : HttpRequest) : UInt16 :=
  req.port?.getD req.scheme.defaultPort

/-- Canonical `Host` header value (omits default port 80/443 per RFC 9110 & AWS SigV4). -/
def hostHeader (req : HttpRequest) : String :=
  match req.port? with
  | some p => if p != req.scheme.defaultPort then s!"{req.host}:{p}" else req.host
  | none => req.host

def setHeader (req : HttpRequest) (name value : String) : HttpRequest :=
  let existsKey := req.headers.any (fun kv => eqIgnoreAsciiCase kv.1 name)
  if existsKey then
    { req with headers := req.headers.map fun (k, v) =>
        if eqIgnoreAsciiCase k name then (k, value) else (k, v) }
  else
    { req with headers := req.headers ++ [(name, value)] }

def removeHeader (req : HttpRequest) (name : String) : HttpRequest :=
  { req with headers := req.headers.filter (fun kv => !eqIgnoreAsciiCase kv.1 name) }

def header? (req : HttpRequest) (name : String) : Option String :=
  (req.headers.find? (fun kv => eqIgnoreAsciiCase kv.1 name)).map Prod.snd

end HttpRequest

namespace HttpResponse

def header? (resp : HttpResponse) (name : String) : Option String :=
  (resp.headers.find? (fun kv => eqIgnoreAsciiCase kv.1 name)).map Prod.snd

end HttpResponse

/-- AWS SigV4 RFC 3986 percent-encoding (unreserved: `A-Za-z0-9-_.~`). -/
def awsUriEncode (input : String) (encodeSlash : Bool) : String := Id.run do
  let bs := input.toUTF8
  let mut chars : Array Char := Array.emptyWithCapacity bs.size
  for i in [:bs.size] do
    let b := bs.get! i
    let isAlnum :=
      (b ≥ 'A'.toNat.toUInt8 && b ≤ 'Z'.toNat.toUInt8) ||
      (b ≥ 'a'.toNat.toUInt8 && b ≤ 'z'.toNat.toUInt8) ||
      (b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8)
    let isUnreserved :=
      isAlnum ||
      b == '-'.toNat.toUInt8 || b == '_'.toNat.toUInt8 ||
      b == '.'.toNat.toUInt8 || b == '~'.toNat.toUInt8 ||
      (!encodeSlash && b == '/'.toNat.toUInt8)
    if isUnreserved then
      chars := chars.push (Char.ofNat b.toNat)
    else
      chars := chars.push '%'
      chars := chars.push (hexDigitUpper (b >>> 4))
      chars := chars.push (hexDigitUpper (b &&& 0x0F))
  return String.ofList chars.toList

/-- Build the AWS SigV4 canonical URI (S3 single-encodes; other AWS services double-encode). -/
def canonicalUri (path service : String) : String :=
  if path.isEmpty || path == "/" then
    "/"
  else
    let normalized := if path.startsWith "/" then path else "/" ++ path
    if service == "s3" then
      awsUriEncode normalized false
    else
      awsUriEncode (awsUriEncode normalized false) false

private def strLt (a b : String) : Bool :=
  a < b

private def insertSortedPair (p : String × String) : List (String × String) → List (String × String)
  | [] => [p]
  | q :: qs =>
      if strLt p.1 q.1 || (p.1 == q.1 && strLt p.2 q.2) then p :: q :: qs
      else q :: insertSortedPair p qs

private def sortPairs (ps : List (String × String)) : List (String × String) :=
  ps.foldl (fun acc p => insertSortedPair p acc) []

/-- Build the AWS SigV4 canonical query string (sorted by encoded key then encoded value). -/
def canonicalQueryString (query : List (String × String)) : String :=
  let encoded := query.map fun (k, v) => (awsUriEncode k true, awsUriEncode v true)
  let sorted := sortPairs encoded
  String.intercalate "&" (sorted.map fun (k, v) => s!"{k}={v}")

def HttpRequest.requestTarget (req : HttpRequest) : String :=
  let base := if req.path.isEmpty then "/" else req.path
  if req.query.isEmpty then base
  else s!"{base}?{canonicalQueryString req.query}"

/-- Normalize header value whitespace per AWS SigV4 Trimall rule. -/
private def trimHeaderValue (val : String) : String := Id.run do
  let cs := val.trimAscii.toString.toList
  let mut out : Array Char := Array.emptyWithCapacity cs.length
  let mut prevSpace := false
  for ch in cs do
    if ch == ' ' || ch == '\t' then
      if !prevSpace then
        out := out.push ' '
        prevSpace := true
    else
      out := out.push ch
      prevSpace := false
  return String.ofList out.toList

/-- Derive the AWS SigV4 signing key (`kSigning`). -/
def deriveSigningKey (secretAccessKey dateStamp region service : String) : ByteArray :=
  let kSecret := ("AWS4" ++ secretAccessKey).toUTF8
  let kDate := hmacSha256 kSecret dateStamp.toUTF8
  let kRegion := hmacSha256 kDate region.toUTF8
  let kService := hmacSha256 kRegion service.toUTF8
  hmacSha256 kService "aws4_request".toUTF8

/-- Detailed SigV4 signing output (supports testing against official AWS vectors). -/
structure SigV4Artifacts where
  canonicalRequest : String
  stringToSign     : String
  signedHeaders    : String
  signature        : String
  authorization    : String
  amzDate          : String
  payloadHash      : String
  deriving BEq, Repr, Inhabited

private def insertSortedStr (s : String) : List String → List String
  | [] => [s]
  | x :: xs =>
      if s == x then x :: xs
      else if strLt s x then s :: x :: xs
      else x :: insertSortedStr s xs

private def computeSigV4Artifacts (req : HttpRequest) (creds : AwsCredentials)
    (region service amzDate dateStamp payloadHash : String) : SigV4Artifacts :=
  let keys : List String := req.headers.foldl (fun acc (k, _) =>
    let lk := asciiLowerStr k
    if lk == "authorization" then acc else insertSortedStr lk acc) []
  let canonicalHeaders := String.join <| keys.map fun lk =>
    let vals := req.headers.filterMap fun (k, v) =>
      if asciiLowerStr k == lk then some (trimHeaderValue v) else none
    s!"{lk}:{String.intercalate "," vals}\n"
  let signedHeaders := String.intercalate ";" keys
  let canonUri := canonicalUri req.path service
  let canonQuery := canonicalQueryString req.query
  let canonicalRequest :=
    s!"{req.method.asStr}\n{canonUri}\n{canonQuery}\n{canonicalHeaders}\n{signedHeaders}\n{payloadHash}"
  let credentialScope := s!"{dateStamp}/{region}/{service}/aws4_request"
  let canonReqHash := sha256Hex canonicalRequest.toUTF8
  let stringToSign :=
    s!"AWS4-HMAC-SHA256\n{amzDate}\n{credentialScope}\n{canonReqHash}"
  let signingKey := deriveSigningKey creds.secretAccessKey dateStamp region service
  let signature := bytesToHexLower (hmacSha256 signingKey stringToSign.toUTF8)
  let authorization :=
    s!"AWS4-HMAC-SHA256 Credential={creds.accessKeyId}/{credentialScope}, SignedHeaders={signedHeaders}, Signature={signature}"
  { canonicalRequest, stringToSign, signedHeaders, signature, authorization, amzDate, payloadHash }

/-- Sign an `HttpRequest` with AWS SigV4 (`host`, `x-amz-date`, `x-amz-content-sha256`,
    optional `x-amz-security-token`, and `authorization`). -/
def signRequest (req : HttpRequest) (creds : AwsCredentials)
    (region service : String) (timestamp : UtcTimestamp) : HttpRequest × SigV4Artifacts :=
  let amzDate := timestamp.amzDate
  let dateStamp := timestamp.dateStamp
  let payloadHash := sha256Hex req.body
  let r1 := req
    |>.setHeader "host" req.hostHeader
    |>.setHeader "x-amz-date" amzDate
    |>.setHeader "x-amz-content-sha256" payloadHash
    |>.removeHeader "authorization"
  let r2 := match creds.sessionToken? with
    | some tok => r1.setHeader "x-amz-security-token" tok
    | none => r1
  let artifacts := computeSigV4Artifacts r2 creds region service amzDate dateStamp payloadHash
  let r3 := r2.setHeader "authorization" artifacts.authorization
  (r3, artifacts)

private def isStrictlySortedStrs : List String → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => strLt a b && isStrictlySortedStrs (b :: rest)

private def stripPrefix? (s pfx : String) : Option String :=
  if s.startsWith pfx then some ((s.drop pfx.length).toString) else none

/-- Cryptographically verify the AWS SigV4 `Authorization` header on an incoming `HttpRequest`:
    - Rejects missing or duplicate `Authorization` headers and duplicate/unknown auth fields (`P2-9`).
    - Validates `Credential`, strictly sorted unique `SignedHeaders` (must include `host` and
      `x-amz-date`), and `Signature`.
    - Validates calendar ranges of `x-amz-date` and date stamp match.
    - Enforces `x-amz-security-token` match (constant-time) and inclusion in `SignedHeaders`
      whenever `creds.sessionToken?` is `some` (and rejects unexpected token when `none`).
    - Verifies `x-amz-content-sha256` against actual body SHA-256 and checks HMAC signature
      in constant time! -/
def verifyRequestSignature (req : HttpRequest) (creds : AwsCredentials) :
    Except String (String × String) := do
  let authHeaders := req.headers.filter fun (k, _) => asciiLowerStr k == "authorization"
  let [(_, auth)] := authHeaders
    | if authHeaders.isEmpty then throw "sigv4: missing Authorization header"
      else throw "sigv4: duplicate Authorization headers rejected"
  let some rest := stripPrefix? auth "AWS4-HMAC-SHA256 "
    | throw "sigv4: unsupported Authorization scheme"
  let parts := (rest.splitOn ",").map (fun p => p.trimAscii.toString)
  let mut credential? : Option String := none
  let mut signedHeaders? : Option String := none
  let mut signature? : Option String := none
  for part in parts do
    if let some v := stripPrefix? part "Credential=" then
      if credential?.isSome then throw "sigv4: duplicate Credential parameter"
      credential? := some v
    else if let some v := stripPrefix? part "SignedHeaders=" then
      if signedHeaders?.isSome then throw "sigv4: duplicate SignedHeaders parameter"
      signedHeaders? := some v
    else if let some v := stripPrefix? part "Signature=" then
      if signature?.isSome then throw "sigv4: duplicate Signature parameter"
      signature? := some v
    else
      throw s!"sigv4: unexpected Authorization parameter '{part}'"
  let some credential := credential? | throw "sigv4: missing Credential"
  let some signedHeadersStr := signedHeaders? | throw "sigv4: missing SignedHeaders"
  let some signature := signature? | throw "sigv4: missing Signature"

  let scopeParts := credential.splitOn "/"
  let [accessKey, dateStamp, region, service, term] := scopeParts
    | throw s!"sigv4: malformed Credential scope: {credential}"
  if term != "aws4_request" then
    throw s!"sigv4: invalid Credential terminator: {term}"
  if accessKey != creds.accessKeyId then
    throw s!"sigv4: unknown access key id: {accessKey}"

  let some amzDate := req.header? "x-amz-date"
    | throw "sigv4: missing x-amz-date"
  let parsedTs ← UtcTimestamp.parseAmzDate amzDate
  if parsedTs.dateStamp != dateStamp then
    throw "sigv4: x-amz-date does not match Credential date stamp"

  let signedNames := (signedHeadersStr.splitOn ";").map asciiLowerStr
  if signedNames.isEmpty || signedNames.any String.isEmpty || !isStrictlySortedStrs signedNames then
    throw "sigv4: SignedHeaders must be non-empty, unique, and strictly sorted"
  if !signedNames.contains "host" || !signedNames.contains "x-amz-date" then
    throw "sigv4: SignedHeaders must include host and x-amz-date"

  -- Enforce x-amz-security-token binding when temporary STS credentials are used!
  match creds.sessionToken?, req.header? "x-amz-security-token" with
  | some expectedTok, some gotTok =>
      if !constantTimeEq expectedTok.toUTF8 gotTok.toUTF8 then
        throw "sigv4: x-amz-security-token mismatch"
      if !signedNames.contains "x-amz-security-token" then
        throw "sigv4: x-amz-security-token must be included in SignedHeaders"
  | some _, none =>
      throw "sigv4: missing required x-amz-security-token"
  | none, some _ =>
      throw "sigv4: unexpected x-amz-security-token for static credentials"
  | none, none => pure ()

  let expectedPayloadHash := sha256Hex req.body
  match req.header? "x-amz-content-sha256" with
  | some hdrHash =>
      if hdrHash != expectedPayloadHash then
        throw s!"sigv4: x-amz-content-sha256 mismatch: header={hdrHash}, body={expectedPayloadHash}"
  | none => pure ()

  let mut canonicalHeaders := ""
  for name in signedNames do
    let vals := req.headers.filterMap fun (k, v) =>
      if asciiLowerStr k == name then some (trimHeaderValue v) else none
    if vals.isEmpty then
      throw s!"sigv4: signed header '{name}' missing from request"
    canonicalHeaders := canonicalHeaders ++ s!"{name}:{String.intercalate "," vals}\n"

  let canonUri := canonicalUri req.path service
  let canonQuery := canonicalQueryString req.query
  let canonicalRequest :=
    s!"{req.method.asStr}\n{canonUri}\n{canonQuery}\n{canonicalHeaders}\n{signedHeadersStr}\n{expectedPayloadHash}"
  let credentialScope := s!"{dateStamp}/{region}/{service}/aws4_request"
  let stringToSign :=
    s!"AWS4-HMAC-SHA256\n{amzDate}\n{credentialScope}\n{sha256Hex canonicalRequest.toUTF8}"
  let signingKey := deriveSigningKey creds.secretAccessKey dateStamp region service
  let expectedSig := bytesToHexLower (hmacSha256 signingKey stringToSign.toUTF8)
  if !constantTimeEq signature.toUTF8 expectedSig.toUTF8 then
    throw s!"sigv4: signature mismatch"
  return (region, service)

end IxDE.Infra.Aws

import IxDE.Infra.Spec
import IxDE.Infra.Machine
import IxDE.Infra.Aws.SigV4
import IxDE.Infra.Aws.Xml
import IxDE.Server.Unix

/-!
# `IxDE.Infra.Aws.Transport` — CRLF-Safe, Bounded HTTP/1.1 Transport & Fault-Injecting Mock AWS

Security hardening (P1-12 + defense-in-depth):
- **`validateHttpRequest`**: rejects CR (`\r`), LF (`\n`), NUL (`\0`), control chars, and
  invalid RFC 9110 header tokens in host, path, request target, and all headers (CRLF /
  HTTP request-smuggling defense!).
- **`checkEndpointPolicy`**: strips trailing DNS dots (`ec2.us-east-1.amazonaws.com.`) and
  blocks live `*.amazonaws.com` / `.amazonaws.com.cn` / `.amazonaws.eu` / GovCloud hosts
  fail-closed unless `allowLiveAws := true`.
- **`parseHttp1Response`**: enforces strict `maxResponseBytes` cap BEFORE allocation across
  `Content-Length`, `Transfer-Encoding: chunked`, and EOF-delimited bodies (rejects
  oversized `Content-Length`, duplicate conflicting `Content-Length`, and `TE+CL` smuggling!).
- **`curlLiveTransport`**: opt-in HTTPS/HTTP transport via `curl` subprocess with no shell
  interpolation, stdin body piping, timeout/size bounds, and fail-closed live-AWS guard.
- **`MockAwsState` & `MockAwsTransport`**: deterministic in-process adversarial AWS simulator
  with optional cryptographic SigV4 verification, crash-mid-`CreateFleet`, 8-hour `ClientToken`
  expiry, `IdempotentParameterMismatch`, `DryRun=true`, per-region capacity/quota/throttle faults,
  S3 `412` / checksum / Object-Lock / 1-bit transit corruption, and Cost Explorer responses.

Zero `partial`, zero `unsafe`, zero JSON imports, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Infra.Aws

open IxDE.Infra
open IxDE.Infra.Aws.Xml

/-- Default maximum HTTP response size (64 MiB). -/
def DEFAULT_MAX_RESPONSE_BYTES : Nat := 64 * 1024 * 1024

/-- Maximum number of HTTP response headers accepted per response. -/
def MAX_HTTP_HEADERS : Nat := 256

/-- Maximum byte length of any single HTTP status or header line (16 KiB). -/
def MAX_HTTP_HEADER_LINE_BYTES : Nat := 16 * 1024

/-! ## 1. Request CRLF / Smuggling Validation & Live-AWS Endpoint Guard -/

private def isRfc9110Tchar (b : UInt8) : Bool :=
  (b ≥ 'a'.toNat.toUInt8 && b ≤ 'z'.toNat.toUInt8) ||
  (b ≥ 'A'.toNat.toUInt8 && b ≤ 'Z'.toNat.toUInt8) ||
  (b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8) ||
  b == '!'.toNat.toUInt8 || b == '#'.toNat.toUInt8 || b == '$'.toNat.toUInt8 ||
  b == '%'.toNat.toUInt8 || b == '&'.toNat.toUInt8 || b == '\''.toNat.toUInt8 ||
  b == '*'.toNat.toUInt8 || b == '+'.toNat.toUInt8 || b == '-'.toNat.toUInt8 ||
  b == '.'.toNat.toUInt8 || b == '^'.toNat.toUInt8 || b == '_'.toNat.toUInt8 ||
  b == '`'.toNat.toUInt8 || b == '|'.toNat.toUInt8 || b == '~'.toNat.toUInt8

private def isValidHeaderName (name : String) : Bool := Id.run do
  let bs := name.toUTF8
  if bs.size == 0 then return false
  for i in [:bs.size] do
    if !isRfc9110Tchar (bs.get! i) then return false
  return true

private def isValidHeaderValue (val : String) : Bool := Id.run do
  let bs := val.toUTF8
  for i in [:bs.size] do
    let b := bs.get! i
    -- Reject CR (0x0D), LF (0x0A), NUL (0x00), DEL (0x7F), and all control chars except HTAB (0x09).
    if b == 0x09 then continue
    if b < 0x20 || b == 0x7F then return false
  return true

private def isValidHost (host : String) : Bool := Id.run do
  let bs := host.toUTF8
  if bs.size == 0 || bs.size > 255 then return false
  for i in [:bs.size] do
    let b := bs.get! i
    let ok :=
      (b ≥ 'a'.toNat.toUInt8 && b ≤ 'z'.toNat.toUInt8) ||
      (b ≥ 'A'.toNat.toUInt8 && b ≤ 'Z'.toNat.toUInt8) ||
      (b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8) ||
      b == '-'.toNat.toUInt8 || b == '.'.toNat.toUInt8 ||
      b == '['.toNat.toUInt8 || b == ']'.toNat.toUInt8 || b == ':'.toNat.toUInt8
    if !ok then return false
  return true

private def isValidRequestTarget (target : String) : Bool := Id.run do
  let bs := target.toUTF8
  if bs.size == 0 then return false
  for i in [:bs.size] do
    let b := bs.get! i
    -- Reject whitespace (incl. space, tab), CR, LF, NUL, DEL, control chars, and fragment '#'.
    if b <= 0x20 || b >= 0x7F || b == '#'.toNat.toUInt8 then return false
  return true

/-- Fail-closed HTTP/1.1 request validation rejecting CRLF injection, NUL bytes,
    malformed header names/values, invalid hosts, and malformed request targets (P1-12). -/
def validateHttpRequest (req : HttpRequest) : Except String Unit := do
  if !isValidHost req.host then
    throw s!"transport: invalid HTTP host '{req.host}'"
  if !isValidHeaderValue req.hostHeader then
    throw s!"transport: invalid HTTP Host header '{req.hostHeader}'"
  let pathToCheck := if req.path.isEmpty then "/" else req.path
  if !isValidRequestTarget pathToCheck then
    throw "transport: invalid characters (CRLF/whitespace/control/#) in HTTP request path"
  if !isValidRequestTarget req.requestTarget then
    throw "transport: invalid characters in HTTP request target"
  for (k, v) in req.headers do
    if !isValidHeaderName k then
      throw s!"transport: invalid HTTP header name (CRLF/':'/control rejected)"
    if !isValidHeaderValue v then
      throw s!"transport: invalid HTTP header value for '{k}' (CRLF/control rejected)"
  pure ()

private def dropTrailingDots (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (· == '.')).reverse

/-- Fail-closed live-AWS endpoint guard with trailing-dot DNS normalization
    (blocks `ec2.us-east-1.amazonaws.com.` as well as `ec2.us-east-1.amazonaws.com`!). -/
def checkEndpointPolicy (allowLiveAws : Bool) (host : String) : Except String Unit :=
  let normalized := dropTrailingDots (asciiLowerStr host)
  let isLiveAws :=
    normalized == "amazonaws.com" ||
    normalized.endsWith ".amazonaws.com" ||
    normalized.endsWith ".amazonaws.com.cn" ||
    normalized.endsWith ".amazonaws.eu" ||
    normalized.endsWith ".c2s.ic.gov" ||
    normalized.endsWith ".sc2s.sgov.gov"
  if isLiveAws && !allowLiveAws then
    .error s!"transport: live AWS endpoint blocked by safety guard: {host}"
  else
    .ok ()

/-! ## 2. Bounded HTTP/1.1 Response Parser (Malicious `Content-Length` & Chunked DoS Defense) -/

private def findByteFrom (bs : ByteArray) (start : Nat) (target : UInt8) : Option Nat := Id.run do
  for i in [start:bs.size] do
    if bs.get! i == target then return some i
  return none

private def readLineBounded (bs : ByteArray) (pos : Nat) (maxLen : Nat) :
    Except String (Option (String × Nat)) := do
  if pos >= bs.size then return none
  let limit := min bs.size (pos + maxLen)
  let mut lf? : Option Nat := none
  for i in [pos:limit] do
    if bs.get! i == 0x0A then
      lf? := some i
      break
  match lf? with
  | none =>
      if limit < bs.size then
        throw s!"transport: HTTP line exceeds {maxLen}-byte safety limit"
      else
        throw "transport: unterminated HTTP line (missing CRLF)"
  | some lfIdx =>
      -- RFC 9112 strict CRLF enforcement: reject bare LF (P2-9).
      if lfIdx == pos || bs.get! (lfIdx - 1) != 0x0D then
        throw "transport: bare LF rejected in HTTP/1.1 framing (RFC 9112 requires CRLF)"
      let raw := bs.extract pos (lfIdx - 1)
      match String.fromUTF8? raw with
      | some s => return some (s, lfIdx + 1)
      | none => throw "transport: non-UTF8 HTTP header line"

private def parseAsciiNat (s : String) : Option Nat := Id.run do
  let bs := s.trimAscii.toString.toUTF8
  if bs.size == 0 || bs.size > 20 then return none
  let mut acc : Nat := 0
  for i in [:bs.size] do
    let b := bs.get! i
    if b < '0'.toNat.toUInt8 || b > '9'.toNat.toUInt8 then return none
    acc := acc * 10 + (b.toNat - '0'.toNat)
  return some acc

private def parseHexNat (s : String) : Option Nat := Id.run do
  let bs := s.trimAscii.toString.toUTF8
  if bs.size == 0 || bs.size > 16 then return none
  let mut acc : Nat := 0
  for i in [:bs.size] do
    let b := bs.get! i
    let d? : Option Nat :=
      if b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8 then some (b.toNat - '0'.toNat)
      else if b ≥ 'a'.toNat.toUInt8 && b ≤ 'f'.toNat.toUInt8 then some (10 + b.toNat - 'a'.toNat)
      else if b ≥ 'A'.toNat.toUInt8 && b ≤ 'F'.toNat.toUInt8 then some (10 + b.toNat - 'A'.toNat)
      else none
    let some d := d? | return none
    acc := acc * 16 + d
  return some acc

private def decodeChunkedBodyBounded (bs : ByteArray) (startPos maxResponseBytes : Nat) :
    Except String ByteArray := do
  let mut out := ByteArray.empty
  let mut pos := startPos
  let mut finished := false
  for _ in [:bs.size + 1] do
    match ← readLineBounded bs pos MAX_HTTP_HEADER_LINE_BYTES with
    | none => throw "transport: truncated chunked HTTP body (missing 0-size terminator)"
    | some (sizeLine, nextPos) =>
        let hexPart := match sizeLine.splitOn ";" with | h :: _ => h | [] => ""
        let some chunkSize := parseHexNat hexPart
          | throw s!"transport: invalid HTTP chunk size '{hexPart}'"
        if chunkSize == 0 then
          -- Validate chunked trailer section terminates cleanly with an empty CRLF line (P2-9).
          let mut tPos := nextPos
          let mut trailerTerminated := false
          for _ in [:MAX_HTTP_HEADERS + 1] do
            match ← readLineBounded bs tPos MAX_HTTP_HEADER_LINE_BYTES with
            | none => throw "transport: truncated chunked HTTP trailer (missing terminating CRLF)"
            | some (tLine, tNext) =>
                tPos := tNext
                if tLine.isEmpty then
                  trailerTerminated := true
                  break
          if !trailerTerminated then
            throw "transport: unterminated chunked HTTP trailer section"
          finished := true
          break
        -- Check response bound BEFORE any allocation/copy (P1-12 DoS defense)!
        if chunkSize > maxResponseBytes || out.size + chunkSize > maxResponseBytes then
          throw s!"transport: chunked HTTP response exceeds {maxResponseBytes}-byte cap"
        if nextPos + chunkSize + 2 > bs.size then
          throw "transport: truncated HTTP chunk payload"
        if bs.get! (nextPos + chunkSize) != 0x0D || bs.get! (nextPos + chunkSize + 1) != 0x0A then
          throw "transport: missing CRLF trailer after HTTP chunk"
        out := out ++ bs.extract nextPos (nextPos + chunkSize)
        pos := nextPos + chunkSize + 2
  if !finished then
    throw "transport: unterminated chunked HTTP response"
  return out

private def splitOnceColon (line : String) : Option (String × String) :=
  let bs := line.toUTF8
  match findByteFrom bs 0 ':'.toNat.toUInt8 with
  | none => none
  | some idx =>
      match String.fromUTF8? (bs.extract 0 idx), String.fromUTF8? (bs.extract (idx + 1) bs.size) with
      | some k, some v => some (k, v)
      | _, _ => none

private def parseSingleHttp1Head (raw : ByteArray) (startPos : Nat) :
    Except String (Nat × Array (String × String) × Option Nat × Bool × Bool × Nat) := do
  let some (statusLine, afterStatus) ← readLineBounded raw startPos MAX_HTTP_HEADER_LINE_BYTES
    | throw "transport: empty HTTP response"
  let statusParts := statusLine.splitOn " "
  let (verStr, statusStr) ← match statusParts with
    | ver :: code :: _ => pure (ver, code)
    | _ => throw s!"transport: malformed HTTP status line '{statusLine}'"
  if verStr != "HTTP/1.1" && verStr != "HTTP/1.0" then
    throw s!"transport: unsupported HTTP version '{verStr}' (expected HTTP/1.0 or HTTP/1.1)"
  let some status := parseAsciiNat statusStr
    | throw s!"transport: invalid HTTP status code '{statusStr}'"
  if status < 100 || status > 599 then
    throw s!"transport: out-of-range HTTP status code {status}"

  let mut pos := afterStatus
  let mut headers : Array (String × String) := #[]
  let mut contentLength? : Option Nat := none
  let mut hasTransferEncoding := false
  let mut chunked := false
  let mut headerEndFound := false

  for _ in [:MAX_HTTP_HEADERS + 1] do
    match ← readLineBounded raw pos MAX_HTTP_HEADER_LINE_BYTES with
    | none => break
    | some (line, nextPos) =>
        pos := nextPos
        if line.isEmpty then
          headerEndFound := true
          break
        if headers.size >= MAX_HTTP_HEADERS then
          throw s!"transport: HTTP response exceeds {MAX_HTTP_HEADERS} headers"
        let some (kRaw, vRaw) := splitOnceColon line
          | throw s!"transport: malformed HTTP header line '{line}'"
        let name := asciiLowerStr kRaw.trimAscii.toString
        let val := vRaw.trimAscii.toString
        if name == "content-length" then
          let some cl := parseAsciiNat val
            | throw s!"transport: malformed Content-Length '{val}'"
          match contentLength? with
          | some prev =>
              if prev != cl then
                throw s!"transport: conflicting duplicate Content-Length ({prev} vs {cl})"
          | none => contentLength? := some cl
        else if name == "transfer-encoding" then
          hasTransferEncoding := true
          let codings := (val.splitOn ",").map (fun c => asciiLowerStr c.trimAscii.toString)
            |>.filter (!·.isEmpty)
          if codings.isEmpty then
            throw "transport: empty Transfer-Encoding header"
          for c in codings do
            if c != "chunked" && c != "identity" then
              throw s!"transport: unsupported Transfer-Encoding coding '{c}'"
          if codings.getLast? == some "chunked" then
            chunked := true
          else if codings.any (· == "chunked") then
            throw "transport: 'chunked' must be the final Transfer-Encoding coding"
        headers := headers.push (name, val)

  if !headerEndFound then
    throw "transport: unterminated HTTP response headers"
  if hasTransferEncoding && contentLength?.isSome then
    throw "transport: rejected ambiguous Transfer-Encoding + Content-Length"
  return (status, headers, contentLength?, hasTransferEncoding, chunked, pos)

/-- Strictly parse an HTTP/1.1 response with:
    - RFC 9112 CRLF-only framing & `HTTP/1.0`/`HTTP/1.1` version check (`P2-9`),
    - Automatic skipping of `1xx` interim responses (e.g. `100 Continue`, `P1-10`),
    - Bounded header count & line length,
    - Strict `Content-Length` / chunked / EOF body caps checked BEFORE allocation, and
    - Any `Transfer-Encoding` + `Content-Length` smuggling rejection (`P1-12` / `P2-9`). -/
def parseHttp1Response (maxResponseBytes : Nat) (isHead : Bool) (raw : ByteArray) :
    Except String HttpResponse := do
  let mut curPos : Nat := 0
  let mut finalHead? : Option (Nat × Array (String × String) × Option Nat × Bool × Bool × Nat) := none
  -- Skip up to 4 interim `1xx` responses (e.g. `HTTP/1.1 100 Continue\r\n\r\n`, P1-10).
  for _ in [:5] do
    let head@(status, _, _, _, _, nextPos) ← parseSingleHttp1Head raw curPos
    if status >= 100 && status < 200 then
      curPos := nextPos
    else
      finalHead? := some head
      break
  let some (status, headers, contentLength?, _hasTe, chunked, pos) := finalHead?
    | throw "transport: HTTP response ended after 1xx interim status without final response"

  let body ←
    if isHead || status == 204 || status == 304 then
      pure ByteArray.empty
    else if chunked then
      decodeChunkedBodyBounded raw pos maxResponseBytes
    else match contentLength? with
      | some cl =>
          -- Reject malicious Content-Length BEFORE any allocation/extraction (P1-12)!
          if cl > maxResponseBytes then
            throw s!"transport: Content-Length {cl} exceeds {maxResponseBytes}-byte cap"
          if pos + cl > raw.size then
            throw s!"transport: truncated HTTP body (expected {cl} bytes, got {raw.size - pos})"
          pure (raw.extract pos (pos + cl))
      | none =>
          let rem := raw.size - pos
          if rem > maxResponseBytes then
            throw s!"transport: HTTP response body ({rem} bytes) exceeds {maxResponseBytes}-byte cap"
          pure (raw.extract pos raw.size)

  return { status, headers := headers.toList, body }

/-! ## 3. Transport Trait & Opt-In `curl` Live HTTPS Transport -/

/-- Transport abstraction allowing both opt-in live HTTPS execution and deterministic
    in-process adversarial fault-injection mocks. -/
structure AwsTransport where
  execute : HttpRequest → IO (Except String HttpResponse)

private def escapeCurlConfigStr (s : String) : String := Id.run do
  let mut out : Array Char := Array.emptyWithCapacity s.length
  for ch in s.toList do
    if ch == '\\' then out := out ++ #['\\', '\\']
    else if ch == '"' then out := out ++ #['\\', '"']
    else if ch == '\r' || ch == '\n' || ch.toNat == 0 then out := out.push ' '
    else out := out.push ch
  return String.ofList out.toList

/-- Format `curl --config -` stdin payload carrying all HTTP headers (incl. `Authorization`
    and `x-amz-security-token`) plus `Expect:` to disable `100-continue` — NEVER exposing
    sensitive credentials in process `argv` (`P1-10`). -/
def formatCurlHeaderConfig (headers : List (String × String)) : String := Id.run do
  let mut lines : Array String := #["header = \"Expect:\""]
  for (k, v) in headers do
    let line := s!"{k}: {v}"
    lines := lines.push s!"header = \"{escapeCurlConfigStr line}\""
  return String.intercalate "\n" lines.toList ++ "\n"

/-- Build sanitized `curl` `argv` containing ZERO request headers or credentials (`P1-10`). -/
def buildCurlArgs (url protoRule method : String) (timeoutSec maxResponseBytes : Nat)
    (bodyFile? : Option String) : Array String := Id.run do
  let mut args : Array String := #[
    "--silent", "--show-error", "--http1.1", "--include",
    "--proto", protoRule,
    "--max-time", toString timeoutSec,
    "--max-filesize", toString maxResponseBytes,
    "-X", method,
    "--config", "-"
  ]
  if let some bf := bodyFile? then
    args := args.push "--data-binary"
    args := args.push s!"@{bf}"
  args := args.push "--"
  args := args.push url
  return args

/-- Bounded binary stream reader enforcing `hardCapBytes` BEFORE full buffering (`P1-10`).
    Returns `.error` immediately once the stream exceeds `hardCapBytes`. -/
private def readHandleBounded (h : IO.FS.Handle) (hardCapBytes : Nat) :
    IO (Except String ByteArray) := do
  let mut out := ByteArray.empty
  let maxIters := hardCapBytes / 4096 + 4096
  for _ in [:maxIters] do
    let remaining := if out.size <= hardCapBytes then hardCapBytes - out.size + 1 else 1
    let toRead := min 65536 remaining
    let chunk ← h.read toRead.toUSize
    if chunk.isEmpty then
      return .ok out
    if out.size + chunk.size > hardCapBytes then
      return .error s!"transport: stream exceeded {hardCapBytes}-byte safety cap before buffering"
    out := out ++ chunk
  return .error s!"transport: stream exceeded bounded read iteration cap"

/-- Write sensitive HTTP request body bytes into a fresh OS-CSPRNG-named `0600` file inside a
    verified private `0700` directory via `O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`, flushing
    (`fsync`) and explicitly closing the descriptor BEFORE returning so `curl` reads a fully
    committed, owner-only file with zero `/tmp` filename prediction (`P2-2`). -/
def writeSecretTempFile0600 (prefixTag : String) (content : ByteArray) :
    IO (Except String (System.FilePath × System.FilePath)) := do
  let runtimeBase : System.FilePath ← do
    match ← IO.getEnv "XDG_RUNTIME_DIR" with
    | some d => if !d.isEmpty then pure (System.FilePath.mk d) else pure (System.FilePath.mk "/tmp")
    | none =>
      match ← IO.getEnv "TMPDIR" with
      | some d => if !d.isEmpty then pure (System.FilePath.mk d) else pure (System.FilePath.mk "/tmp")
      | none => pure (System.FilePath.mk "/tmp")
  let mkDirRes : Except String (System.FilePath × System.FilePath) ←
    try
      let dirNonce ← IxDE.Server.Unix.csprngHex 16
      let fileNonce ← IxDE.Server.Unix.csprngHex 16
      let tmpDir := runtimeBase / s!"ixde-aws-{dirNonce}"
      -- Atomically create & verify owner-only `0700` directory (`O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`).
      IxDE.Server.Unix.ensurePrivateDir tmpDir.toString
      let tmpPath := tmpDir / s!"{prefixTag}-{fileNonce}.tmp"
      pure (.ok (tmpDir, tmpPath))
    catch e =>
      pure (.error s!"transport: failed to allocate 0700 CSPRNG temp body dir: {e}")
  match mkDirRes with
  | .error e => return .error e
  | .ok (tmpDir, tmpPath) =>
    try
      -- `writeFileExcl` creates `0600` via `O_CREAT|O_EXCL|O_NOFOLLOW|O_CLOEXEC`, writes all bytes,
      -- calls `fsync(fd)`, and explicitly calls `close(fd)` before returning!
      IxDE.Server.Unix.writeFileExcl tmpPath.toString content
      return .ok (tmpDir, tmpPath)
    catch e =>
      try IO.FS.removeFile tmpPath catch _ => pure ()
      try IO.FS.removeDir tmpDir catch _ => pure ()
      return .error s!"transport: temp body write failed: {e}"

/-- Opt-in HTTPS/HTTP transport via `curl` subprocess (`P1-10`, `P2-2` hardened):
    - Passes ALL headers (`Authorization`, `x-amz-security-token`, `Expect:`) strictly via
      stdin `--config -` (NEVER in process `argv` / `/proc/<pid>/cmdline`!).
    - Places body files inside a CSPRNG-named `0700` private dir via `Unix.writeFileExcl`
      (`O_CREAT|O_EXCL|O_NOFOLLOW|O_CLOEXEC`, `0600`, `fsync`, explicit `close(fd)` before spawn).
    - Disables `Expect: 100-continue` via `header = "Expect:"` AND skips `1xx` responses.
    - Enforces bounded stdout reading BEFORE `parseHttp1Response` (kills `curl` immediately
      if an endpoint streams > `maxResponseBytes` + header headroom, defeating chunked OOM!).
    - Enforces CRLF validation & fail-closed live-AWS guard blocking `*.amazonaws.com`. -/
def curlLiveTransport (timeoutSec : Nat := 30)
    (maxResponseBytes : Nat := DEFAULT_MAX_RESPONSE_BYTES)
    (allowLiveAws : Bool := false) : AwsTransport where
  execute := fun req => do
    match validateHttpRequest req with
    | .error e => return .error e
    | .ok () => pure ()
    match checkEndpointPolicy allowLiveAws req.host with
    | .error e => return .error e
    | .ok () => pure ()
    let url := s!"{req.scheme.asStr}://{req.hostHeader}{req.requestTarget}"
    let protoRule := match req.scheme with | .https => "=https" | .http => "=http"
    let needsBody := req.body.size > 0 || req.method == .post || req.method == .put
    let bodyTmp? ←
      if needsBody then
        match ← writeSecretTempFile0600 "ixde-curl-body" req.body with
        | .error e => return .error e
        | .ok pair => pure (some pair)
      else pure none
    let cleanupBody : IO Unit := do
      if let some (d, p) := bodyTmp? then
        try IO.FS.removeFile p catch _ => pure ()
        try IO.FS.removeDir d catch _ => pure ()
    let args := buildCurlArgs url protoRule req.method.asStr timeoutSec maxResponseBytes
      (bodyTmp?.map (fun (_, p) => p.toString))
    let cfgBytes := (formatCurlHeaderConfig req.headers).toUTF8
    -- Hard cap on raw stdout (body cap + bounded header headroom) BEFORE full buffering!
    let hardStdoutCap := maxResponseBytes + 262144
    try
      let child ← IO.Process.spawn {
        cmd := "curl"
        args := args
        stdin := .piped
        stdout := .piped
        stderr := .piped
      }
      child.stdin.write cfgBytes
      child.stdin.flush
      let (_, child) ← child.takeStdin
      let stdoutRes ← readHandleBounded child.stdout hardStdoutCap
      match stdoutRes with
      | .error capErr =>
          try child.kill catch _ => pure ()
          let _ ← child.wait
          cleanupBody
          return .error capErr
      | .ok rawStdout =>
          let stderrBytes ← child.stderr.read 16384
          let exitCode ← child.wait
          cleanupBody
          if exitCode != 0 then
            let errText := (String.fromUTF8? stderrBytes).getD "<non-utf8 stderr>"
            return .error s!"transport: curl failed (exit {exitCode}): {errText.trimAscii}"
          return parseHttp1Response maxResponseBytes (req.method == .head) rawStdout
    catch e =>
      cleanupBody
      return .error s!"transport: curl spawn failed: {e}"

/-! ## 4. Deterministic Adversarial Fault-Injecting `MockAwsState` & `MockAwsTransport` -/

structure MockSubnet where
  subnetId         : String
  availabilityZone : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure MockOffering where
  instanceType     : String
  availabilityZone : String
  deriving BEq, DecidableEq, Repr, Inhabited

inductive RegionFleetFault where
  | insufficientCapacity
  | vcpuLimitExceeded
  | throttled
  | dryRunUnauthorized
  deriving BEq, DecidableEq, Repr, Inhabited

structure MockEc2Instance where
  instanceId          : String
  region              : String
  state               : String
  instanceType        : String
  availabilityZone    : String
  clientToken         : String
  specFingerprint     : String
  tags                : List (String × String)
  launchedAtEpoch     : UInt64
  spotReclaimNotified : Bool := false
  deriving BEq, Repr, Inhabited

structure MockTokenEntry where
  clientToken     : String
  region          : String
  specFingerprint : String
  resourceId      : String
  expiresAt       : UInt64
  deriving BEq, Repr, Inhabited

structure MockCapacityReservation where
  reservationId    : String
  region           : String
  availabilityZone : String
  instanceType     : String
  instanceCount    : UInt64
  clientToken      : String
  state            : String
  endDate          : String
  tags             : List (String × String)
  deriving BEq, Repr, Inhabited

structure MockS3Object where
  body       : ByteArray
  etag       : String
  sha256B64  : String
  objectLock : Option String := none
  deriving BEq, Repr, Inhabited

/-- Complete deterministic mock AWS state across EC2, S3, and Cost Explorer. -/
structure MockAwsState where
  clockEpochSec           : UInt64 := 1798500000
  verifySigv4Creds?       : Option AwsCredentials := none
  nextInstanceNum         : Nat := 1
  nextReservationNum      : Nat := 1
  launchCount             : Nat := 0
  dryRunCount             : Nat := 0
  sigv4VerifiedCount      : Nat := 0
  recordedClientTokens    : List (String × String) := []
  subnets                 : List (String × List MockSubnet) := [
    ("us-east-1", [
      { subnetId := "subnet-use1-a", availabilityZone := "us-east-1a" },
      { subnetId := "subnet-use1-b", availabilityZone := "us-east-1b" }
    ]),
    ("us-west-2", [
      { subnetId := "subnet-usw2-a", availabilityZone := "us-west-2a" }
    ])
  ]
  offerings               : List (String × List MockOffering) := [
    ("us-east-1", [
      { instanceType := "g7e.24xlarge", availabilityZone := "us-east-1a" },
      { instanceType := "g7e.8xlarge", availabilityZone := "us-east-1b" },
      { instanceType := "r8i.4xlarge", availabilityZone := "us-east-1a" }
    ]),
    ("us-west-2", [
      { instanceType := "g7e.24xlarge", availabilityZone := "us-west-2a" },
      { instanceType := "g7e.8xlarge", availabilityZone := "us-west-2a" },
      { instanceType := "r8i.4xlarge", availabilityZone := "us-west-2a" }
    ])
  ]
  regionFaults            : List (String × RegionFleetFault) := []
  /-- If true, next `CreateFleet` creates the box & caches `ClientToken` for 28800 s,
      then simulates an abrupt transport crash BEFORE returning `InstanceId`! -/
  crashAfterLaunchOnce    : Bool := false
  /-- If true, next `CreateFleet` in a throttled region STILL creates the box silently
      before returning 503 Throttling (testing multi-region reconciliation!). -/
  silentLaunchOnThrottle  : Bool := false
  instances               : List MockEc2Instance := []
  tokenCache              : List MockTokenEntry := []
  reservations            : List MockCapacityReservation := []
  s3Objects               : List (String × MockS3Object) := []
  /-- Fault hook: `(fullKey, byteIndex)` to XOR with `0x01` during S3 GET! -/
  s3CorruptOnGet          : List (String × Nat) := []
  /-- CostExplorer observed USD decimal strings keyed by `ixde:LeaseId`. -/
  ceCostsUsd              : List (String × String) := []
  deriving Repr, Inhabited

namespace MockAwsState

private def assocGet {α : Type} (xs : List (String × α)) (k : String) : Option α :=
  (xs.find? (fun kv => kv.1 == k)).map Prod.snd

private def assocSet {α : Type} (xs : List (String × α)) (k : String) (v : α) :
    List (String × α) :=
  if xs.any (fun kv => kv.1 == k) then
    xs.map fun kv => if kv.1 == k then (k, v) else kv
  else
    xs ++ [(k, v)]

private def hexVal (b : UInt8) : Option UInt8 :=
  if b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8 then some (b - '0'.toNat.toUInt8)
  else if b ≥ 'a'.toNat.toUInt8 && b ≤ 'f'.toNat.toUInt8 then some (10 + b - 'a'.toNat.toUInt8)
  else if b ≥ 'A'.toNat.toUInt8 && b ≤ 'F'.toNat.toUInt8 then some (10 + b - 'A'.toNat.toUInt8)
  else none

private def percentDecode (s : String) : String := Id.run do
  let bs := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity bs.size
  let mut i : Nat := 0
  for _ in [:bs.size] do
    if i >= bs.size then break
    let b := bs.get! i
    if b == '%'.toNat.toUInt8 && i + 2 < bs.size then
      match hexVal (bs.get! (i + 1)), hexVal (bs.get! (i + 2)) with
      | some hi, some lo =>
          out := out.push ((hi <<< 4) ||| lo)
          i := i + 3
      | _, _ =>
          out := out.push b
          i := i + 1
    else if b == '+'.toNat.toUInt8 then
      out := out.push 0x20
      i := i + 1
    else
      out := out.push b
      i := i + 1
  return (String.fromUTF8? out).getD s

private def parseFormUrlencoded (body : ByteArray) : List (String × String) :=
  let s := (String.fromUTF8? body).getD ""
  if s.isEmpty then []
  else
    (s.splitOn "&").filterMap fun pair =>
      if pair.isEmpty then none
      else match pair.splitOn "=" with
        | [k] => some (percentDecode k, "")
        | k :: vs => some (percentDecode k, percentDecode (String.intercalate "=" vs))
        | [] => none

private def xmlOk (xml : String) : HttpResponse :=
  { status := 200
    headers := [("content-type", "text/xml; charset=utf-8")]
    body := xml.toUTF8 }

private def xmlErr (status : Nat) (code message : String) : HttpResponse :=
  let xml := s!"<Response><Errors><Error><Code>{escapeXml code}</Code><Message>{escapeXml message}</Message></Error></Errors></Response>"
  { status := status
    headers := [("content-type", "text/xml; charset=utf-8")]
    body := xml.toUTF8 }

private def pad4 (n : Nat) : String :=
  let s := toString n
  if s.length >= 4 then s else String.ofList (List.replicate (4 - s.length) '0') ++ s

private def extractTags (form : List (String × String)) (resourceType : String) :
    List (String × String) := Id.run do
  let mut tags : List (String × String) := []
  for r in [1:9] do
    if assocGet form s!"TagSpecification.{r}.ResourceType" == some resourceType then
      for t in [1:33] do
        match assocGet form s!"TagSpecification.{r}.Tag.{t}.Key",
              assocGet form s!"TagSpecification.{r}.Tag.{t}.Value" with
        | some k, some v => tags := assocSet tags k v
        | _, _ => break
  return tags

def advanceClock (st : MockAwsState) (deltaSec : UInt64) : MockAwsState :=
  { st with clockEpochSec := satAddUInt64 st.clockEpochSec deltaSec }

def setRegionFault (st : MockAwsState) (region : String) (fault : RegionFleetFault) : MockAwsState :=
  { st with regionFaults := assocSet st.regionFaults region fault }

def setCeCostUsd (st : MockAwsState) (leaseId usd : String) : MockAwsState :=
  { st with ceCostsUsd := assocSet st.ceCostsUsd leaseId usd }

def corruptS3OnGet (st : MockAwsState) (fullKey : String) (byteIdx : Nat) : MockAwsState :=
  { st with s3CorruptOnGet := assocSet st.s3CorruptOnGet fullKey byteIdx }

def triggerSpotReclaimNotice (st : MockAwsState) (instanceId : String) : MockAwsState × Bool :=
  let found := st.instances.any fun i => i.instanceId == instanceId && i.state == "running"
  if !found then (st, false)
  else
    let updated := st.instances.map fun i =>
      if i.instanceId == instanceId then { i with spotReclaimNotified := true } else i
    ({ st with instances := updated }, true)

def liveInstancesByLease (st : MockAwsState) (leaseId : String) : List String :=
  st.instances.filterMap fun i =>
    if assocGet i.tags "ixde:LeaseId" == some leaseId && i.state != "terminated" then
      some i.instanceId
    else none

def hasLiveToken (st : MockAwsState) (region token : String) : Bool :=
  st.tokenCache.any fun e =>
    e.region == region && e.clientToken == token && st.clockEpochSec.toNat < e.expiresAt.toNat

private def inferRegionService (req : HttpRequest) : String × String :=
  match req.header? "authorization" with
  | none => ("us-east-1", "ec2")
  | some auth =>
      match auth.splitOn "Credential=" with
      | _ :: rest :: _ =>
          let cred := match rest.splitOn "," with | c :: _ => c | [] => ""
          match cred.splitOn "/" with
          | _ :: _ :: reg :: svc :: _ => (reg, svc)
          | _ => ("us-east-1", "ec2")
      | _ => ("us-east-1", "ec2")

private def handleEc2DescribeSubnets (st : MockAwsState) (region : String) : HttpResponse :=
  let list := (assocGet st.subnets region).getD []
  let items := String.join <| list.map fun s =>
    s!"<item><subnetId>{escapeXml s.subnetId}</subnetId><availabilityZone>{escapeXml s.availabilityZone}</availabilityZone></item>"
  xmlOk s!"<DescribeSubnetsResponse><subnetSet>{items}</subnetSet></DescribeSubnetsResponse>"

private def handleEc2DescribeOfferings (st : MockAwsState) (region : String)
    (form : List (String × String)) : HttpResponse :=
  let filterTypes := form.filterMap fun (k, v) =>
    if k.startsWith "Filter.1.Value." then some v else none
  let list := (assocGet st.offerings region).getD []
  let items := String.join <| list.filterMap fun o =>
    if filterTypes.isEmpty || filterTypes.contains o.instanceType then
      some s!"<item><instanceType>{escapeXml o.instanceType}</instanceType><location>{escapeXml o.availabilityZone}</location></item>"
    else none
  xmlOk s!"<DescribeInstanceTypeOfferingsResponse><instanceTypeOfferingSet>{items}</instanceTypeOfferingSet></DescribeInstanceTypeOfferingsResponse>"

private def handleEc2CreateFleet (st : MockAwsState) (region : String)
    (form : List (String × String)) : MockAwsState × Except String HttpResponse :=
  if assocGet form "DryRun" == some "true" then
    let st1 := { st with dryRunCount := st.dryRunCount + 1 }
    if assocGet st1.regionFaults region == some .dryRunUnauthorized then
      (st1, .ok (xmlErr 403 "UnauthorizedOperation" "You are not authorized to perform this operation."))
    else
      (st1, .ok (xmlErr 412 "DryRunOperation" "Request would have succeeded, but DryRun flag is set."))
  else
    let clientToken := (assocGet form "ClientToken").getD ""
    if clientToken.length != 64 then
      (st, .ok (xmlErr 400 "InvalidParameterValue" "ixde requires deterministic 64-hex B2M16 ClientToken"))
    else
      let stRec := { st with recordedClientTokens := st.recordedClientTokens ++ [(region, clientToken)] }
      let tags := extractTags form "instance"
      let required := ["ixde:ManagedBy", "ixde:LeaseId", "ixde:IntentHash", "ixde:ExpiresAt", "ixde:MaxCostCents"]
      match required.find? (fun k => (assocGet tags k).isNone) with
      | some missing =>
          (stRec, .ok (xmlErr 400 "MissingTag" s!"mandatory tag '{missing}' missing from CreateFleet"))
      | none =>
          let itype := (assocGet form "LaunchTemplateConfigs.1.Overrides.1.InstanceType").getD "g7e.24xlarge"
          let subnetId := (assocGet form "LaunchTemplateConfigs.1.Overrides.1.SubnetId").getD ""
          let specFp := (assocGet form "IxdeSpecAddress").getD s!"{region}:{itype}:{subnetId}"
          -- Check per-region 8-hour ClientToken idempotency cache FIRST!
          match stRec.tokenCache.find? (fun e =>
              e.region == region && e.clientToken == clientToken &&
              stRec.clockEpochSec.toNat < e.expiresAt.toNat) with
          | some entry =>
              if entry.specFingerprint == specFp then
                let baseResp := xmlOk s!"<CreateFleetResponse><fleetId>fleet-ixde</fleetId><ixdeIdempotentReplay>true</ixdeIdempotentReplay><fleetInstanceSet><item><instanceIds><item>{escapeXml entry.resourceId}</item></instanceIds></item></fleetInstanceSet></CreateFleetResponse>"
                let resp := { baseResp with headers := baseResp.headers ++ [("x-ixde-idempotent-replay", "true")] }
                (stRec, .ok resp)
              else
                (stRec, .ok (xmlErr 400 "IdempotentParameterMismatch" "ClientToken already used with different CreateFleet spec"))
          | none =>
              -- Check per-region fault injection.
              let mkLaunch (stIn : MockAwsState) : MockAwsState × String :=
                let az :=
                  ((assocGet stIn.subnets region).getD []).find? (fun s => s.subnetId == subnetId)
                  |>.map (·.availabilityZone)
                  |>.getD s!"{region}a"
                let iid := s!"i-ixde-{pad4 stIn.nextInstanceNum}"
                let inst : MockEc2Instance := {
                  instanceId := iid, region, state := "running", instanceType := itype,
                  availabilityZone := az, clientToken, specFingerprint := specFp,
                  tags, launchedAtEpoch := stIn.clockEpochSec
                }
                let tokEntry : MockTokenEntry := {
                  clientToken, region, specFingerprint := specFp, resourceId := iid,
                  expiresAt := satAddUInt64 stIn.clockEpochSec AWS_CLIENT_TOKEN_TTL_SEC
                }
                ({ stIn with
                    nextInstanceNum := stIn.nextInstanceNum + 1
                    launchCount := stIn.launchCount + 1
                    instances := stIn.instances ++ [inst]
                    tokenCache := stIn.tokenCache ++ [tokEntry] }, iid)
              match assocGet stRec.regionFaults region with
              | some .insufficientCapacity =>
                  (stRec, .ok (xmlOk s!"<CreateFleetResponse><fleetId>fleet-miss</fleetId><errorSet><item><errorCode>InsufficientInstanceCapacity</errorCode><errorMessage>No capacity</errorMessage><launchTemplateAndOverrides><overrides><instanceType>{escapeXml itype}</instanceType><subnetId>{escapeXml subnetId}</subnetId></overrides></launchTemplateAndOverrides></item></errorSet></CreateFleetResponse>"))
              | some .vcpuLimitExceeded =>
                  (stRec, .ok (xmlOk s!"<CreateFleetResponse><fleetId>fleet-quota</fleetId><errorSet><item><errorCode>VcpuLimitExceeded</errorCode><errorMessage>vCPU quota exceeded</errorMessage><launchTemplateAndOverrides><overrides><instanceType>{escapeXml itype}</instanceType><subnetId>{escapeXml subnetId}</subnetId></overrides></launchTemplateAndOverrides></item></errorSet></CreateFleetResponse>"))
              | some .throttled =>
                  if stRec.silentLaunchOnThrottle then
                    let (stLaunched, _) := mkLaunch { stRec with silentLaunchOnThrottle := false }
                    (stLaunched, .ok (xmlErr 503 "RequestLimitExceeded" "Request limit exceeded"))
                  else
                    (stRec, .ok (xmlErr 503 "RequestLimitExceeded" "Request limit exceeded"))
              | some .dryRunUnauthorized =>
                  (stRec, .ok (xmlErr 403 "UnauthorizedOperation" "Unauthorized"))
              | none =>
                  let (stLaunched, iid) := mkLaunch stRec
                  if stLaunched.crashAfterLaunchOnce then
                    ({ stLaunched with crashAfterLaunchOnce := false },
                      .error "transport: simulated crash mid-CreateFleet before InstanceId ack")
                  else
                    (stLaunched, .ok (xmlOk s!"<CreateFleetResponse><fleetId>fleet-ixde</fleetId><fleetInstanceSet><item><instanceIds><item>{escapeXml iid}</item></instanceIds></item></fleetInstanceSet></CreateFleetResponse>"))

private def handleEc2DescribeInstances (st : MockAwsState) (region : String)
    (form : List (String × String)) : HttpResponse :=
  let filterName? := assocGet form "Filter.1.Name"
  let filterVal? := assocGet form "Filter.1.Value.1"
  let idFilters := form.filterMap fun (k, v) => if k.startsWith "InstanceId." then some v else none
  let items := String.join <| st.instances.filterMap fun inst =>
    if inst.region != region then none
    else if !idFilters.isEmpty && !idFilters.contains inst.instanceId then none
    else
      let filterOk := match filterName?, filterVal? with
        | some "tag:ixde:LeaseId", some lid => assocGet inst.tags "ixde:LeaseId" == some lid
        | some "client-token", some tok => inst.clientToken == tok
        | _, _ => true
      if !filterOk then none
      else
        let tagXml := String.join <| inst.tags.map fun (k, v) =>
          s!"<item><key>{escapeXml k}</key><value>{escapeXml v}</value></item>"
        some s!"<item><instanceId>{escapeXml inst.instanceId}</instanceId><instanceType>{escapeXml inst.instanceType}</instanceType><clientToken>{escapeXml inst.clientToken}</clientToken><instanceState><name>{escapeXml inst.state}</name></instanceState><placement><availabilityZone>{escapeXml inst.availabilityZone}</availabilityZone></placement><tagSet>{tagXml}</tagSet></item>"
  xmlOk s!"<DescribeInstancesResponse><reservationSet><item><instancesSet>{items}</instancesSet></item></reservationSet></DescribeInstancesResponse>"

private def handleEc2ChangeState (st : MockAwsState) (form : List (String × String))
    (newState : String) : MockAwsState × HttpResponse :=
  match assocGet form "InstanceId.1" with
  | none => (st, xmlErr 400 "MissingParameter" "missing InstanceId.1")
  | some iid =>
      match st.instances.find? (fun i => i.instanceId == iid) with
      | none => (st, xmlErr 400 "InvalidInstanceID.NotFound" s!"instance {iid} not found")
      | some inst =>
          if inst.state == "terminated" && newState != "terminated" then
            (st, xmlErr 400 "IncorrectInstanceState" "cannot transition terminated instance")
          else
            let updated := st.instances.map fun i =>
              if i.instanceId == iid then { i with state := newState } else i
            ({ st with instances := updated },
              xmlOk s!"<InstanceStateChangeResponse><instancesSet><item><instanceId>{escapeXml iid}</instanceId><currentState><name>{escapeXml newState}</name></currentState></item></instancesSet></InstanceStateChangeResponse>")

private def handleEc2ModifyAttr (st : MockAwsState) (form : List (String × String)) :
    MockAwsState × HttpResponse :=
  match assocGet form "InstanceId", assocGet form "InstanceType.Value" with
  | some iid, some newType =>
      match st.instances.find? (fun i => i.instanceId == iid) with
      | none => (st, xmlErr 400 "InvalidInstanceID.NotFound" "not found")
      | some inst =>
          if inst.state != "stopped" then
            (st, xmlErr 400 "IncorrectInstanceState" "instance must be stopped before resizing")
          else
            let updated := st.instances.map fun i =>
              if i.instanceId == iid then { i with instanceType := newType } else i
            ({ st with instances := updated },
              xmlOk "<ModifyInstanceAttributeResponse><return>true</return></ModifyInstanceAttributeResponse>")
  | _, _ => (st, xmlErr 400 "MissingParameter" "missing InstanceId or InstanceType.Value")

private def handleEc2CreateCr (st : MockAwsState) (region : String)
    (form : List (String × String)) : MockAwsState × HttpResponse :=
  let clientToken := (assocGet form "ClientToken").getD ""
  if clientToken.length != 64 then
    (st, xmlErr 400 "InvalidParameterValue" "CapacityReservation requires 64-hex B2M16 ClientToken")
  else
    let az := (assocGet form "AvailabilityZone").getD ""
    let itype := (assocGet form "InstanceType").getD ""
    let count := (assocGet form "InstanceCount" |>.bind parseAsciiNat).getD 1
    let endDate := (assocGet form "EndDate").getD ""
    let fp := s!"cr:{region}:{az}:{itype}:{count}"
    match st.tokenCache.find? (fun e =>
        e.region == region && e.clientToken == clientToken &&
        st.clockEpochSec.toNat < e.expiresAt.toNat) with
    | some entry =>
        if entry.specFingerprint == fp then
          (st, xmlOk s!"<CreateCapacityReservationResponse><capacityReservation><capacityReservationId>{escapeXml entry.resourceId}</capacityReservationId></capacityReservation></CreateCapacityReservationResponse>")
        else
          (st, xmlErr 400 "IdempotentParameterMismatch" "ClientToken already used for a different CapacityReservation")
    | none =>
        let crId := s!"cr-ixde-{pad4 st.nextReservationNum}"
        let tags := extractTags form "capacity-reservation"
        let cr : MockCapacityReservation := {
          reservationId := crId, region, availabilityZone := az, instanceType := itype,
          instanceCount := UInt64.ofNat count, clientToken, state := "active", endDate, tags
        }
        let tokEntry : MockTokenEntry := {
          clientToken, region, specFingerprint := fp, resourceId := crId,
          expiresAt := satAddUInt64 st.clockEpochSec AWS_CLIENT_TOKEN_TTL_SEC
        }
        ({ st with
            nextReservationNum := st.nextReservationNum + 1
            reservations := st.reservations ++ [cr]
            tokenCache := st.tokenCache ++ [tokEntry] },
          xmlOk s!"<CreateCapacityReservationResponse><capacityReservation><capacityReservationId>{escapeXml crId}</capacityReservationId></capacityReservation></CreateCapacityReservationResponse>")

private def handleEc2CancelCr (st : MockAwsState) (form : List (String × String)) :
    MockAwsState × HttpResponse :=
  match assocGet form "CapacityReservationId" with
  | none => (st, xmlErr 400 "MissingParameter" "missing CapacityReservationId")
  | some crId =>
      if !st.reservations.any (fun r => r.reservationId == crId) then
        (st, xmlErr 400 "InvalidCapacityReservationId.NotFound" "not found")
      else
        let updated := st.reservations.map fun r =>
          if r.reservationId == crId then { r with state := "cancelled" } else r
        ({ st with reservations := updated },
          xmlOk "<CancelCapacityReservationResponse><return>true</return></CancelCapacityReservationResponse>")

private def handleS3 (st : MockAwsState) (req : HttpRequest) : MockAwsState × HttpResponse :=
  let fullKey :=
    if req.path.startsWith "/" then (req.path.drop 1).toString else req.path
  match req.method with
  | .put =>
      let actualSha := sha256Base64 req.body
      match req.header? "x-amz-checksum-sha256" with
      | none => (st, xmlErr 400 "InvalidRequest" "missing mandatory x-amz-checksum-sha256 header")
      | some hdrSha =>
          if hdrSha != actualSha then
            (st, xmlErr 400 "BadDigest" "x-amz-checksum-sha256 does not match payload")
          else if req.header? "x-amz-server-side-encryption" != some "aws:kms" then
            (st, xmlErr 403 "AccessDenied" "SSE-KMS (aws:kms) required on S3 CAS PUT")
          else
            -- Enforce If-None-Match: *
            if req.header? "if-none-match" == some "*" then
              match assocGet st.s3Objects fullKey with
              | some existing =>
                  let base := xmlErr 412 "PreconditionFailed" "If-None-Match:* failed: object exists"
                  (st, { base with headers := base.headers ++ [("etag", existing.etag)] })
              | none =>
                  let etag := s!"\"{bytesToHexLower ((sha256 req.body).extract 0 16)}\""
                  let obj : MockS3Object := {
                    body := req.body, etag, sha256B64 := actualSha,
                    objectLock := req.header? "x-amz-object-lock-mode"
                  }
                  ({ st with s3Objects := assocSet st.s3Objects fullKey obj },
                    { status := 200, headers := [("etag", etag)], body := ByteArray.empty })
            else if let some wantEtag := req.header? "if-match" then
              match assocGet st.s3Objects fullKey with
              | some existing =>
                  if existing.etag == wantEtag then
                    let etag := s!"\"{bytesToHexLower ((sha256 req.body).extract 0 16)}\""
                    let obj : MockS3Object := {
                      body := req.body, etag, sha256B64 := actualSha,
                      objectLock := req.header? "x-amz-object-lock-mode"
                    }
                    ({ st with s3Objects := assocSet st.s3Objects fullKey obj },
                      { status := 200, headers := [("etag", etag)], body := ByteArray.empty })
                  else
                    let base := xmlErr 412 "PreconditionFailed" "If-Match ETag mismatch"
                    (st, { base with headers := base.headers ++ [("etag", existing.etag)] })
              | none =>
                  (st, xmlErr 412 "PreconditionFailed" "If-Match target missing")
            else
              let etag := s!"\"{bytesToHexLower ((sha256 req.body).extract 0 16)}\""
              let obj : MockS3Object := {
                body := req.body, etag, sha256B64 := actualSha,
                objectLock := req.header? "x-amz-object-lock-mode"
              }
              ({ st with s3Objects := assocSet st.s3Objects fullKey obj },
                { status := 200, headers := [("etag", etag)], body := ByteArray.empty })
  | .get =>
      match assocGet st.s3Objects fullKey with
      | none => (st, xmlErr 404 "NoSuchKey" "The specified key does not exist.")
      | some obj =>
          let body := match assocGet st.s3CorruptOnGet fullKey with
            | some byteIdx =>
                if byteIdx < obj.body.size then
                  obj.body.set! byteIdx (obj.body.get! byteIdx ^^^ 0x01)
                else obj.body
            | none => obj.body
          (st, { status := 200
                 headers := [("etag", obj.etag), ("x-amz-checksum-sha256", obj.sha256B64)]
                 body := body })
  | _ => (st, xmlErr 405 "MethodNotAllowed" "unsupported S3 method")

private def handleCe (st : MockAwsState) (req : HttpRequest) : HttpResponse :=
  let bodyStr := (String.fromUTF8? req.body).getD ""
  let matchedUsd :=
    (st.ceCostsUsd.find? (fun (lid, _) => (bodyStr.splitOn lid).length > 1))
    |>.map Prod.snd
    |>.getD "0.00"
  let payload :=
    "{\"ResultsByTime\":[{\"TimePeriod\":{\"Start\":\"2026-12-28\",\"End\":\"2026-12-29\"},\"Total\":{\"UnblendedCost\":{\"Amount\":\"" ++
    matchedUsd ++ "\",\"Unit\":\"USD\"}}}]}"
  { status := 200
    headers := [("content-type", "application/x-amz-json-1.1")]
    body := payload.toUTF8 }

/-- Execute one HTTP request against `MockAwsState` (enforcing `validateHttpRequest` and
    optional cryptographic AWS SigV4 verification!). -/
def handleRequest (st : MockAwsState) (req : HttpRequest) :
    MockAwsState × Except String HttpResponse :=
  match validateHttpRequest req with
  | .error e => (st, .error e)
  | .ok () =>
      let sigRes : Except HttpResponse (MockAwsState × String × String) :=
        match st.verifySigv4Creds? with
        | some creds =>
            match verifyRequestSignature req creds with
            | .ok (reg, svc) => .ok ({ st with sigv4VerifiedCount := st.sigv4VerifiedCount + 1 }, reg, svc)
            | .error e => .error (xmlErr 403 "SignatureDoesNotMatch" e)
        | none =>
            let (reg, svc) := inferRegionService req
            .ok (st, reg, svc)
      match sigRes with
      | .error errResp => (st, .ok errResp)
      | .ok (st1, region, service) =>
          match service with
          | "ec2" =>
              let form := parseFormUrlencoded req.body
              match (assocGet form "Action").getD "" with
              | "DescribeSubnets" => (st1, .ok (st1.handleEc2DescribeSubnets region))
              | "DescribeInstanceTypeOfferings" => (st1, .ok (st1.handleEc2DescribeOfferings region form))
              | "CreateFleet" => st1.handleEc2CreateFleet region form
              | "DescribeInstances" => (st1, .ok (st1.handleEc2DescribeInstances region form))
              | "StartInstances" => let (s2, r) := st1.handleEc2ChangeState form "running"; (s2, .ok r)
              | "StopInstances" => let (s2, r) := st1.handleEc2ChangeState form "stopped"; (s2, .ok r)
              | "TerminateInstances" => let (s2, r) := st1.handleEc2ChangeState form "terminated"; (s2, .ok r)
              | "ModifyInstanceAttribute" => let (s2, r) := st1.handleEc2ModifyAttr form; (s2, .ok r)
              | "CreateCapacityReservation" => let (s2, r) := st1.handleEc2CreateCr region form; (s2, .ok r)
              | "CancelCapacityReservation" => let (s2, r) := st1.handleEc2CancelCr form; (s2, .ok r)
              | other => (st1, .ok (xmlErr 400 "InvalidAction" s!"unsupported EC2 action '{other}'"))
          | "s3" =>
              let (s2, r) := st1.handleS3 req
              (s2, .ok r)
          | "ce" => (st1, .ok (st1.handleCe req))
          | other => (st1, .ok (xmlErr 400 "UnknownService" s!"unsupported service '{other}'"))

end MockAwsState

/-- Stateful in-process fault-injecting mock AWS transport. -/
structure MockAwsTransport where
  stateRef : IO.Ref MockAwsState

namespace MockAwsTransport

def create (init : MockAwsState := {}) : IO MockAwsTransport := do
  return { stateRef := ← IO.mkRef init }

def transport (m : MockAwsTransport) : AwsTransport where
  execute := fun req => do
    let st ← m.stateRef.get
    let (st', res) := st.handleRequest req
    m.stateRef.set st'
    return res

def clockFn (m : MockAwsTransport) : IO UInt64 := do
  return (← m.stateRef.get).clockEpochSec

end MockAwsTransport

end IxDE.Infra.Aws

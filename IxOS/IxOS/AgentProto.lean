import IxOS.Fs
import IxOS.Abi
import IxOS.Net
import IxOS.Util.Common
import IxOS.Json
import IxOS.AgentEdit

/-!
# `IxOS.AgentProto` — Pure-Ix, Zero-`NatLib` LLM HTTP/1.1 + OpenAI JSON Protocol & Cross-SIP ABI

Provides the 100% pure-Ix, zero-`NatLib`, `IxCC`-compilable wire protocol, OpenAI-compatible
`/v1/chat/completions` JSON codec, and CR/LF-injection-guarded HTTP/1.1 framing & RFC 9112
chunked decoder for IxAgent (IxOS's capability-confined AI coding agent SIP):

1. **First-Order Cross-SIP Model-Gateway Wire Protocol (`LlmReq` / `LlmResp`)**:
   - Zero nullary constructors so every message is a uniform `IxCC` heap cell at slab offset
     `640`, ready for Ix 0.6.0 B2M16 type-hash pinning in `IxOS.Abi`.
2. **Agent Conversation & Tool Data Model (`AgentToolCall`, `AgentMsg`, `LlmReply`, `HttpResponse`)**:
   - Supports system/user/assistant/tool turns, multi-tool calls, and decoded HTTP responses.
3. **OpenAI `/v1/chat/completions` JSON Builder & Response Parser**:
   - `defaultToolSchemasJson`: 7 Phase 1 capability-confined coding tools (`list_dir`,
     `stat_path`, `read_file`, `write_file`, `edit_file`, `delete_file`, `search_file`).
   - `agentMsgToJson`, `buildChatRequestJson`, `buildChatRequestBytes`.
   - `parseChatResponseBytes`, `parseChatResponse`: supports both OpenAI stringified JSON
     `function.arguments` and Ollama-style direct JSON object `function.arguments`, failing
     closed on malformed `choices`, `message`, or invalid `arguments` JSON.
4. **CR/LF-Guarded HTTP/1.1 POST Framing & RFC 9112 Chunked Decoder**:
   - `buildHttpPostJsonBytes`: fails closed on empty `host`/`path`, `path` not starting with
     `'/'`, or CR (`0x0D`) / LF (`0x0A`) / NUL (`0x00`) in `host`, `path`, or `apiKey`.
   - `decodeChunkedBodyBytes`: strict RFC 9112 chunked transfer decoder with 1 MiB per-chunk
     guard (`maxChunkSizeBytes = 1048576`), trailer handling, and fail-closed truncation checks.
   - `parseHttpResponseBytes`: strict HTTP/1.x status-line parser, case-insensitive
     `Transfer-Encoding: ...chunked...` and `Content-Length` header scanner, and exact-length
     truncation checking.
-/

set_option autoImplicit false

namespace IxOS.AgentProto

open IxOS.Fs
open IxOS.Util
open IxOS.Json
open IxOS.Net (hasCrLfBytes hasCrLfStr)

/-! ## 1. First-Order Cross-SIP Typed Model-Gateway Wire Protocol (`LlmReq` / `LlmResp`) -/

/-- First-order cross-SIP request from IxAgent to the LLM Gateway SIP (tags `0..2`; zero
nullary constructors so every message is a uniform `IxCC` heap cell at slab offset `640`). -/
inductive LlmReq where
  | chat     (reqId : UInt64) (model : String) (payloadJson : ByteArray)
  | getInfo  (dummy : UInt64)
  | quit     (code : UInt64)

/-- First-order cross-SIP response from the LLM Gateway SIP to IxAgent (tags `0..3`; zero
nullary constructors so every response is a uniform `PF_R` `IxCC` heap cell at slab offset `640`). -/
inductive LlmResp where
  | okChat   (reqId statusCode : UInt64) (bodyJson : ByteArray)
  | okInfo   (provider : String) (maxContextBytes : UInt64)
  | okUnit   (code : UInt64)
  | err      (errno : UInt64) (msg : String)

/-! ## 2. Agent Conversation & Tool Data Model -/

/-- Parsed LLM tool invocation preserving both the decoded `JsonVal` arguments and the raw
JSON arguments string required when echoing assistant turns back to the provider. -/
structure AgentToolCall where
  callId  : String
  name    : String
  argsVal : IxOS.Json.JsonVal
  argsRaw : String
  deriving Repr

/-- Conversation turn in an IxAgent chat transcript. -/
inductive AgentMsg where
  | system    (content : String)
  | user      (content : String)
  | assistant (content : String) (toolCalls : List AgentToolCall)
  | tool      (callId name content : String)
  deriving Repr

/-- Decoded assistant reply extracted from `choices[0]` of `/v1/chat/completions`. -/
structure LlmReply where
  content      : String
  toolCalls    : List AgentToolCall
  finishReason : String
  deriving Repr

/-- Decoded HTTP/1.1 response returned by `parseHttpResponseBytes`. -/
structure HttpResponse where
  statusCode : UInt64
  body       : List UInt8
  deriving Repr

/-! ## 3. OpenAI `/v1/chat/completions` JSON Request Builder & Response Parser -/

private def mkSchemaProp (ty desc : String) : JsonVal :=
  .jObj [("type", .jStr ty), ("description", .jStr desc)]

private def strListToJsonRev (acc : List JsonVal) : List String → List JsonVal
  | [] => revAcc [] acc
  | s :: rest => strListToJsonRev (.jStr s :: acc) rest

private def mkToolSchema (name desc : String) (props : List (String × JsonVal))
    (required : List String) : JsonVal :=
  .jObj [
    ("type", .jStr "function"),
    ("function", .jObj [
      ("name", .jStr name),
      ("description", .jStr desc),
      ("parameters", .jObj [
        ("type", .jStr "object"),
        ("properties", .jObj props),
        ("required", .jArr (strListToJsonRev [] required))
      ])
    ])
  ]

/-- OpenAI tool definitions for the 7 Phase 1 capability-confined IxAgent coding tools:
`list_dir`, `stat_path`, `read_file`, `write_file`, `edit_file`, `delete_file`, and
`search_file`. Zero `NatLib`. -/
def defaultToolSchemasJson : JsonVal :=
  .jArr [
    mkToolSchema "list_dir" "List directory entries in workspace."
      [("path", mkSchemaProp "string" "Relative dir path (default '.')")]
      [],
    mkToolSchema "stat_path" "Get metadata for a workspace path."
      [("path", mkSchemaProp "string" "Relative path")]
      ["path"],
    mkToolSchema "read_file" "Read a file or 1-indexed line range."
      [ ("path", mkSchemaProp "string" "Relative file path"),
        ("start_line", mkSchemaProp "integer" "Optional 1-indexed start line"),
        ("end_line", mkSchemaProp "integer" "Optional 1-indexed end line") ]
      ["path"],
    mkToolSchema "write_file" "Write full content to a workspace file."
      [ ("path", mkSchemaProp "string" "Relative file path"),
        ("content", mkSchemaProp "string" "Full file content") ]
      ["path", "content"],
    mkToolSchema "edit_file" "Replace exact target text in a file."
      [ ("path", mkSchemaProp "string" "Relative file path"),
        ("target", mkSchemaProp "string" "Exact text to replace"),
        ("replacement", mkSchemaProp "string" "Replacement text"),
        ("replace_all", mkSchemaProp "boolean" "Replace all occurrences if true") ]
      ["path", "target", "replacement"],
    mkToolSchema "delete_file" "Delete a file in workspace."
      [("path", mkSchemaProp "string" "Relative file path")]
      ["path"],
    mkToolSchema "search_file" "Search a file for literal substring lines."
      [ ("path", mkSchemaProp "string" "Relative file path"),
        ("pattern", mkSchemaProp "string" "Literal substring pattern") ]
      ["path", "pattern"]
  ]

private def toolCallToJson (tc : AgentToolCall) : JsonVal :=
  .jObj [
    ("id", .jStr tc.callId),
    ("type", .jStr "function"),
    ("function", .jObj [
      ("name", .jStr tc.name),
      ("arguments", .jStr tc.argsRaw)
    ])
  ]

private def toolCallsToJsonRev (acc : List JsonVal) : List AgentToolCall → List JsonVal
  | [] => revAcc [] acc
  | tc :: rest => toolCallsToJsonRev (toolCallToJson tc :: acc) rest

/-- Encode one `AgentMsg` into its OpenAI `/v1/chat/completions` JSON message object
(zero `NatLib`). -/
def agentMsgToJson : AgentMsg → JsonVal
  | .system content =>
    .jObj [("role", .jStr "system"), ("content", .jStr content)]
  | .user content =>
    .jObj [("role", .jStr "user"), ("content", .jStr content)]
  | .assistant content toolCalls =>
    match toolCalls with
    | [] =>
      .jObj [("role", .jStr "assistant"), ("content", .jStr content)]
    | _ :: _ =>
      .jObj [
        ("role", .jStr "assistant"),
        ("content", .jStr content),
        ("tool_calls", .jArr (toolCallsToJsonRev [] toolCalls))
      ]
  | .tool callId name content =>
    .jObj [
      ("role", .jStr "tool"),
      ("tool_call_id", .jStr callId),
      ("name", .jStr name),
      ("content", .jStr content)
    ]

private def msgsToJsonRev (acc : List JsonVal) : List AgentMsg → List JsonVal
  | [] => revAcc [] acc
  | m :: rest => msgsToJsonRev (agentMsgToJson m :: acc) rest

/-- Build an OpenAI `/v1/chat/completions` JSON request body (`model`, `messages`, and
optional `tools := defaultToolSchemasJson`). Zero `NatLib`. -/
def buildChatRequestJson (model : String) (msgs : List AgentMsg)
    (includeTools : Bool := true) : JsonVal :=
  let msgVals := msgsToJsonRev [] msgs
  if includeTools then
    .jObj [
      ("model", .jStr model),
      ("messages", .jArr msgVals),
      ("tools", defaultToolSchemasJson)
    ]
  else
    .jObj [
      ("model", .jStr model),
      ("messages", .jArr msgVals)
    ]

/-- Serialize an OpenAI `/v1/chat/completions` request to UTF-8 JSON bytes (zero `NatLib`). -/
def buildChatRequestBytes (model : String) (msgs : List AgentMsg)
    (includeTools : Bool := true) : List UInt8 :=
  encodeJsonBytes (buildChatRequestJson model msgs includeTools)

private def parseToolCallJson (v : JsonVal) : Option AgentToolCall :=
  match v with
  | .jObj _ =>
    let idOpt : Option String :=
      match v.getField "id" with
      | none => some ""
      | some .jNull => some ""
      | some (.jStr cid) => some cid
      | some _ => none
    match idOpt with
    | none => none
    | some callId =>
      match v.getField "function" with
      | some fnVal =>
        match fnVal with
        | .jObj _ =>
          match fnVal.getStr "name" with
          | none => none
          | some fnName =>
            match bytesOfStr fnName with
            | [] => none
            | _ :: _ =>
              match fnVal.getField "arguments" with
              | some (.jStr raw) =>
                match parseJson raw with
                | some argsVal =>
                  some { callId := callId, name := fnName, argsVal := argsVal, argsRaw := raw }
                | none => none
              | some (.jObj fields) =>
                let argsVal : JsonVal := .jObj fields
                some {
                  callId  := callId
                  name    := fnName
                  argsVal := argsVal
                  argsRaw := encodeJson argsVal
                }
              | _ => none
        | _ => none
      | none => none
  | _ => none

private def parseToolCallsRev (acc : List AgentToolCall) :
    List JsonVal → Option (List AgentToolCall)
  | [] => some (revAcc [] acc)
  | item :: rest =>
    match parseToolCallJson item with
    | none => none
    | some tc => parseToolCallsRev (tc :: acc) rest

/-- Parse an OpenAI-compatible `/v1/chat/completions` UTF-8 JSON response body into an
`LlmReply`. Supports both OpenAI stringified JSON `function.arguments` and Ollama-style
direct JSON object `function.arguments`. Fails closed (`none`) on invalid JSON, missing or
empty `choices`, malformed `message`, or invalid tool-call `arguments` JSON. Zero `NatLib`. -/
def parseChatResponseBytes (body : List UInt8) : Option LlmReply :=
  match parseJsonBytes body with
  | none => none
  | some root =>
    match root.getArr "choices" with
    | none => none
    | some choices =>
      match choices with
      | [] => none
      | ch0 :: _ =>
        match ch0 with
        | .jObj _ =>
          let finishReason : String :=
            match ch0.getField "finish_reason" with
            | some (.jStr s) => s
            | _ => ""
          match ch0.getField "message" with
          | some msg =>
            match msg with
            | .jObj _ =>
              let contentOpt : Option String :=
                match msg.getField "content" with
                | none => some ""
                | some .jNull => some ""
                | some (.jStr s) => some s
                | some _ => none
              match contentOpt with
              | none => none
              | some content =>
                let tcsOpt : Option (List AgentToolCall) :=
                  match msg.getField "tool_calls" with
                  | none => some []
                  | some .jNull => some []
                  | some (.jArr items) => parseToolCallsRev [] items
                  | some _ => none
                match tcsOpt with
                | none => none
                | some tcs =>
                  some {
                    content      := content
                    toolCalls    := tcs
                    finishReason := finishReason
                  }
            | _ => none
          | none => none
        | _ => none

/-- Parse an OpenAI-compatible `/v1/chat/completions` JSON `String` into an `LlmReply`
(zero `NatLib`). -/
def parseChatResponse (body : String) : Option LlmReply :=
  parseChatResponseBytes (bytesOfStr body)

/-! ## 4. HTTP/1.1 POST Framing & RFC 9112 Chunked Decoding (Zero `NatLib`) -/

private def concatBytesRev (accRev : List UInt8) : List (List UInt8) → List UInt8
  | [] => revAcc [] accRev
  | xs :: rest => concatBytesRev (revAcc accRev xs) rest

private def concatByteLists (xss : List (List UInt8)) : List UInt8 :=
  concatBytesRev [] xss

/-- Return `true` iff `bs` contains a NUL byte (`0x00`) (zero `NatLib`). -/
def hasNulBytes : List UInt8 → Bool
  | [] => false
  | b :: rest => if u8Eq b 0 then true else hasNulBytes rest

/-- Return `true` iff `s` contains a NUL byte (`0x00`) (zero `NatLib`). -/
def hasNulStr (s : String) : Bool :=
  hasNulBytes (bytesOfStr s)

/-- ASCII bytes of `"POST "`. -/
def httpPostPrefixBytes : List UInt8 :=
  [80, 79, 83, 84, 32]

/-- ASCII bytes of `" HTTP/1.1\r\nHost: "`. -/
def httpPostVerHostBytes : List UInt8 :=
  [32, 72, 84, 84, 80, 47, 49, 46, 49, 13, 10, 72, 111, 115, 116, 58, 32]

/-- ASCII bytes of `"\r\nContent-Type: application/json\r\nAccept: application/json\r\nConnection: close\r\n"`. -/
def httpPostHeadersBytes : List UInt8 :=
  [13, 10,
   67, 111, 110, 116, 101, 110, 116, 45, 84, 121, 112, 101, 58, 32,
   97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 106, 115, 111, 110, 13, 10,
   65, 99, 99, 101, 112, 116, 58, 32,
   97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 106, 115, 111, 110, 13, 10,
   67, 111, 110, 110, 101, 99, 116, 105, 111, 110, 58, 32,
   99, 108, 111, 115, 101, 13, 10]

/-- ASCII bytes of `"Authorization: Bearer "`. -/
def httpAuthBearerBytes : List UInt8 :=
  [65, 117, 116, 104, 111, 114, 105, 122, 97, 116, 105, 111, 110, 58, 32,
   66, 101, 97, 114, 101, 114, 32]

/-- ASCII bytes of `"Content-Length: "`. -/
def httpContentLenBytes : List UInt8 :=
  [67, 111, 110, 116, 101, 110, 116, 45, 76, 101, 110, 103, 116, 104, 58, 32]

/-- ASCII bytes of `"\r\n"`. -/
def httpCrLfBytes : List UInt8 :=
  [13, 10]

/-- ASCII bytes of `"\r\n\r\n"`. -/
def httpCrLfCrLfBytes : List UInt8 :=
  [13, 10, 13, 10]

/-- Lowercase ASCII bytes of `"transfer-encoding"`. -/
private def hdrTransferEncodingBytes : List UInt8 :=
  [116, 114, 97, 110, 115, 102, 101, 114, 45, 101, 110, 99, 111, 100, 105, 110, 103]

/-- Lowercase ASCII bytes of `"content-length"`. -/
private def hdrContentLengthBytes : List UInt8 :=
  [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 104]

/-- Lowercase ASCII bytes of `"chunked"`. -/
private def tokChunkedBytes : List UInt8 :=
  [99, 104, 117, 110, 107, 101, 100]

/-- Build a CR/LF/NUL-guarded HTTP/1.1 `POST` request with JSON body:
`POST <path> HTTP/1.1\r\nHost: <host>\r\nContent-Type: application/json\r\nAccept: application/json\r\nConnection: close\r\n[Authorization: Bearer <apiKey>\r\n]Content-Length: <len>\r\n\r\n<body>`.
Fails closed (`none`) if `host` or `path` is empty, `path` does not start with `'/'`,
or any of `host`, `path`, `apiKey` contains CR (`0x0D`), LF (`0x0A`), or NUL (`0x00`).
Zero `NatLib`. -/
def buildHttpPostJsonBytes (host path apiKey : String) (body : List UInt8) :
    Option (List UInt8) :=
  let hostBs := bytesOfStr host
  let pathBs := bytesOfStr path
  let keyBs  := bytesOfStr apiKey
  if hasCrLfStr host || hasNulBytes hostBs ||
     hasCrLfStr path || hasNulBytes pathBs ||
     hasCrLfStr apiKey || hasNulBytes keyBs then
    none
  else
    match hostBs, pathBs with
    | _ :: _, p0 :: _ =>
      if !u8Eq p0 47 then none
      else
        let bodyLen := listLenU64 body
        let authPart : List UInt8 :=
          match keyBs with
          | [] => []
          | _ :: _ => concatByteLists [httpAuthBearerBytes, keyBs, httpCrLfBytes]
        some (concatByteLists [
          httpPostPrefixBytes,
          pathBs,
          httpPostVerHostBytes,
          hostBs,
          httpPostHeadersBytes,
          authPart,
          httpContentLenBytes,
          u64ToDecBytes bodyLen,
          httpCrLfCrLfBytes,
          body
        ])
    | _, _ => none

/-- Maximum permitted single chunk size in `decodeChunkedBodyBytes` (`1048576` = 1 MiB). -/
def maxChunkSizeBytes : UInt64 := 1048576

private def isOwsByte (b : UInt8) : Bool :=
  u8Eq b 32 || u8Eq b 9

private def dropLeadingOws : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isOwsByte b then dropLeadingOws rest else b :: rest

private def trimOws (bs : List UInt8) : List UInt8 :=
  revAcc [] (dropLeadingOws (revAcc [] (dropLeadingOws bs)))

private def skipChunkExt : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 13 then
      match rest with
      | lf :: after => if u8Eq lf 10 then some after else none
      | [] => none
    else if u8Eq b 10 then none
    else skipChunkExt rest

private def parseChunkLineEnd : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: rest =>
    if isOwsByte b then parseChunkLineEnd rest
    else if u8Eq b 59 then skipChunkExt rest
    else if u8Eq b 13 then
      match rest with
      | lf :: after => if u8Eq lf 10 then some after else none
      | [] => none
    else none

private def parseChunkHexGo (seenDigit : Bool) (acc : UInt64) :
    List UInt8 → Option (UInt64 × List UInt8)
  | [] => none
  | b :: rest =>
    let d := hexValU8 b
    if !u8Eq d 255 then
      let acc' := (acc <<< 4) ||| d.toUInt64
      if u64Lt maxChunkSizeBytes acc' then none
      else parseChunkHexGo true acc' rest
    else if seenDigit then
      match parseChunkLineEnd (b :: rest) with
      | some after => some (acc, after)
      | none => none
    else none

private def takeExactBytesRev (rem : UInt64) (accRev : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => if u64Eq rem 0 then some (accRev, []) else none
  | b :: rest =>
    if u64Eq rem 0 then some (accRev, b :: rest)
    else takeExactBytesRev (rem - 1) (b :: accRev) rest

private def skipTrailerLine : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 13 then
      match rest with
      | lf :: after => if u8Eq lf 10 then some after else none
      | [] => none
    else if u8Eq b 10 then none
    else skipTrailerLine rest

private def skipChunkTrailers (steps : List UInt8) (bs : List UInt8) : Bool :=
  match steps with
  | [] => false
  | _ :: sRest =>
    match bs with
    | [] => false
    | b0 :: r0 =>
      if u8Eq b0 13 then
        match r0 with
        | b1 :: after =>
          if u8Eq b1 10 then
            match after with
            | [] => true
            | _ :: _ => false
          else false
        | [] => false
      else
        match skipTrailerLine (b0 :: r0) with
        | some after => skipChunkTrailers sRest after
        | none => false

private def decodeChunkedLoop (steps : List UInt8) (accRev : List UInt8)
    (bs : List UInt8) : Option (List UInt8) :=
  match steps with
  | [] => none
  | _ :: sRest =>
    match parseChunkHexGo false 0 bs with
    | none => none
    | some (sz, afterLine) =>
      if u64Eq sz 0 then
        if skipChunkTrailers (0 :: afterLine) afterLine then
          some (revAcc [] accRev)
        else
          none
      else
        match takeExactBytesRev sz accRev afterLine with
        | none => none
        | some (accRev', afterData) =>
          match afterData with
          | b0 :: b1 :: nextChunk =>
            if u8Eq b0 13 && u8Eq b1 10 then
              decodeChunkedLoop sRest accRev' nextChunk
            else
              none
          | _ => none

/-- Decode an RFC 9112 `Transfer-Encoding: chunked` body
(`<hex-size>[;ext]\r\n<data>\r\n...0\r\n\r\n`). Rejects malformed hex, missing `\r\n`,
truncated chunks, trailing garbage, and chunk sizes `> 1048576` (1 MiB guard). Zero `NatLib`. -/
def decodeChunkedBodyBytes (bs : List UInt8) : Option (List UInt8) :=
  decodeChunkedLoop (0 :: bs) [] bs

private def asciiLowerByte (b : UInt8) : UInt8 :=
  let v := b.toUInt64
  if u64Lt 64 v && u64Lt v 91 then b + 32 else b

private def bytesEqAsciiCI : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    if u8Eq (asciiLowerByte a) (asciiLowerByte b) then bytesEqAsciiCI as bs else false
  | _, _ => false

private def hasPrefixAsciiCI : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, b :: bs =>
    if u8Eq (asciiLowerByte p) (asciiLowerByte b) then hasPrefixAsciiCI ps bs else false

private def containsAsciiCI (needle : List UInt8) : List UInt8 → Bool
  | [] =>
    match needle with
    | [] => true
    | _ :: _ => false
  | b :: rest =>
    if hasPrefixAsciiCI needle (b :: rest) then true else containsAsciiCI needle rest

private def splitHeaderBody (accRev : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b0 :: r0 =>
    if u8Eq b0 13 then
      match r0 with
      | b1 :: b2 :: b3 :: body =>
        if u8Eq b1 10 && u8Eq b2 13 && u8Eq b3 10 then
          some (revAcc [] accRev, body)
        else
          splitHeaderBody (b0 :: accRev) r0
      | _ => none
    else
      splitHeaderBody (b0 :: accRev) r0

private def splitCrLfLinesRev (curRev : List UInt8) (linesRev : List (List UInt8)) :
    List UInt8 → Option (List (List UInt8))
  | [] => some (revAcc [] (revAcc [] curRev :: linesRev))
  | b :: rest =>
    if u8Eq b 13 then
      match rest with
      | lf :: after =>
        if u8Eq lf 10 then
          splitCrLfLinesRev [] (revAcc [] curRev :: linesRev) after
        else none
      | [] => none
    else if u8Eq b 10 then
      none
    else
      splitCrLfLinesRev (b :: curRev) linesRev rest

/-- Parse an HTTP/1.x status line `HTTP/1.x <3-digit-code>[ <reason>]` rejecting non-HTTP/1.x
versions and out-of-range status codes (must be `100..599`). Zero `NatLib`. -/
private def parseStatusLineBytes (line : List UInt8) : Option UInt64 :=
  match line with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: sp :: d0 :: d1 :: d2 :: tail =>
    if u8Eq b0 72 && u8Eq b1 84 && u8Eq b2 84 && u8Eq b3 80 &&
       u8Eq b4 47 && u8Eq b5 49 && u8Eq b6 46 && isDigitByte b7 &&
       u8Eq sp 32 && isDigitByte d0 && isDigitByte d1 && isDigitByte d2 then
      let okTail :=
        match tail with
        | [] => true
        | t0 :: _ => u8Eq t0 32
      if okTail then
        let code :=
          (d0.toUInt64 - 48) * 100 + (d1.toUInt64 - 48) * 10 + (d2.toUInt64 - 48)
        if !u64Lt code 100 && u64Lt code 600 then some code else none
      else none
    else none
  | _ => none

private def splitHeaderColon (nameRev : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 58 then
      match nameRev with
      | [] => none
      | _ :: _ => some (revAcc [] nameRev, trimOws rest)
    else
      splitHeaderColon (b :: nameRev) rest

private def scanHttpHeaders (isChunked : Bool) (contentLen : Option UInt64) :
    List (List UInt8) → Option (Bool × Option UInt64)
  | [] => some (isChunked, contentLen)
  | line :: rest =>
    match splitHeaderColon [] line with
    | none => none
    | some (name, val) =>
      if bytesEqAsciiCI name hdrTransferEncodingBytes then
        let isChunked' := isChunked || containsAsciiCI tokChunkedBytes val
        scanHttpHeaders isChunked' contentLen rest
      else if bytesEqAsciiCI name hdrContentLengthBytes then
        match parseU64Bound63 val with
        | none => none
        | some n =>
          match contentLen with
          | none => scanHttpHeaders isChunked (some n) rest
          | some prev =>
            if u64Eq prev n then scanHttpHeaders isChunked contentLen rest
            else none
      else
        scanHttpHeaders isChunked contentLen rest

/-- Parse a raw HTTP/1.x response into `{ statusCode, body }`:
- Finds the `\r\n\r\n` header/body boundary.
- Validates the `HTTP/1.x <3-digit-code> ...` status line (`100..599`).
- Scans headers case-insensitively for `Transfer-Encoding: ...chunked...` and
  `Content-Length: <n>` (rejecting malformed or conflicting `Content-Length` headers).
- Decodes chunked bodies via `decodeChunkedBodyBytes`, enforces exact `Content-Length`
  truncation checks when present, or returns raw body bytes on `Connection: close` responses.
Zero `NatLib`. -/
def parseHttpResponseBytes (raw : List UInt8) : Option HttpResponse :=
  match splitHeaderBody [] raw with
  | none => none
  | some (hdrBlock, rawBody) =>
    match splitCrLfLinesRev [] [] hdrBlock with
    | none => none
    | some lines =>
      match lines with
      | [] => none
      | statusLine :: hdrLines =>
        match parseStatusLineBytes statusLine with
        | none => none
        | some statusCode =>
          match scanHttpHeaders false none hdrLines with
          | none => none
          | some (isChunked, contentLen) =>
            if isChunked then
              match decodeChunkedBodyBytes rawBody with
              | none => none
              | some decoded => some { statusCode := statusCode, body := decoded }
            else
              match contentLen with
              | some n =>
                match takeExactBytesRev n [] rawBody with
                | none => none
                | some (bodyRev, _) =>
                  some { statusCode := statusCode, body := revAcc [] bodyRev }
              | none =>
                some { statusCode := statusCode, body := rawBody }

/-! ## 5. Machine-Checked Soundness Theorems (Standard Lean Axioms Only) -/

theorem httpPostPrefixBytes_eq_utf8 :
    httpPostPrefixBytes = bytesOfStr "POST " := by decide

theorem httpPostVerHostBytes_eq_utf8 :
    httpPostVerHostBytes = bytesOfStr " HTTP/1.1\r\nHost: " := by decide

theorem httpPostHeadersBytes_eq_utf8 :
    httpPostHeadersBytes =
      bytesOfStr "\r\nContent-Type: application/json\r\nAccept: application/json\r\nConnection: close\r\n" := by
  decide

theorem httpAuthBearerBytes_eq_utf8 :
    httpAuthBearerBytes = bytesOfStr "Authorization: Bearer " := by decide

theorem httpContentLenBytes_eq_utf8 :
    httpContentLenBytes = bytesOfStr "Content-Length: " := by decide

/-- Fail-closed CR/LF injection guard: any CR (`\r`) or LF (`\n`) in `host` causes
`buildHttpPostJsonBytes` to return `none`. -/
theorem buildHttpPostJsonBytes_rejects_host_crlf (host path apiKey : String) (body : List UInt8)
    (h : hasCrLfStr host = true) :
    buildHttpPostJsonBytes host path apiKey body = none := by
  unfold buildHttpPostJsonBytes
  simp [h]

/-- Fail-closed CR/LF injection guard: any CR (`\r`) or LF (`\n`) in `path` causes
`buildHttpPostJsonBytes` to return `none`. -/
theorem buildHttpPostJsonBytes_rejects_path_crlf (host path apiKey : String) (body : List UInt8)
    (h : hasCrLfStr path = true) :
    buildHttpPostJsonBytes host path apiKey body = none := by
  unfold buildHttpPostJsonBytes
  simp [h]

/-- Fail-closed CR/LF injection guard: any CR (`\r`) or LF (`\n`) in `apiKey` causes
`buildHttpPostJsonBytes` to return `none`. -/
theorem buildHttpPostJsonBytes_rejects_apikey_crlf (host path apiKey : String) (body : List UInt8)
    (h : hasCrLfStr apiKey = true) :
    buildHttpPostJsonBytes host path apiKey body = none := by
  unfold buildHttpPostJsonBytes
  simp [h]

/-- Fail-closed path validation: any `path` that is empty or does not begin with `'/'` (`47`)
causes `buildHttpPostJsonBytes` to return `none`. -/
theorem buildHttpPostJsonBytes_rejects_bad_path (host path apiKey : String) (body : List UInt8)
    (h : ∀ rest, bytesOfStr path ≠ 47 :: rest) :
    buildHttpPostJsonBytes host path apiKey body = none := by
  unfold buildHttpPostJsonBytes
  dsimp only
  split
  · rfl
  · cases hHost : bytesOfStr host with
    | nil => rfl
    | cons _ _ =>
      cases hPath : bytesOfStr path with
      | nil => rfl
      | cons p0 rest =>
        have hne : p0 ≠ 47 := fun heq => h rest (by rw [hPath, heq])
        have hEqFalse : u8Eq p0 47 = false := by
          unfold u8Eq
          have hxor : (p0 ^^^ 47).toNat ≠ 0 := by
            intro hz
            apply hne
            have h0 : p0 ^^^ 47 = 0 := UInt8.toNat_inj.mp hz
            have hcancel : (p0 ^^^ 47) ^^^ 47 = p0 := by
              apply UInt8.toBitVec_inj.mp; simp [BitVec.xor_assoc]
            have hzero : (0 : UInt8) ^^^ 47 = 47 := by
              apply UInt8.toBitVec_inj.mp; simp
            have hstep := congrArg (· ^^^ (47 : UInt8)) h0
            rw [hcancel, hzero] at hstep
            exact hstep
          cases hx : (p0 ^^^ 47).toNat with
          | zero => exact absurd hx hxor
          | succ _ => rfl
        simp [hEqFalse]

private theorem concatBytesRev_eq (accRev : List UInt8) (xss : List (List UInt8)) :
    concatBytesRev accRev xss = accRev.reverse ++ xss.flatten := by
  induction xss generalizing accRev with
  | nil => simp [concatBytesRev, revAcc_eq]
  | cons xs rest ih =>
    simp [concatBytesRev, ih, revAcc_eq, List.append_assoc]

private theorem concatByteLists_eq (xss : List (List UInt8)) :
    concatByteLists xss = xss.flatten := by
  simp [concatByteLists, concatBytesRev_eq]

/-- Valid HTTP/1.1 JSON `POST` requests (both authenticated with `Authorization: Bearer` and
unauthenticated local gateway requests) emit exact headers, `Content-Length`, and body. -/
theorem buildHttpPostJsonBytes_valid_sample :
    buildHttpPostJsonBytes "api.example.com" "/v1/chat/completions" "sk-123"
      (bytesOfStr "{\"a\":1}") =
      some (bytesOfStr
        ("POST /v1/chat/completions HTTP/1.1\r\n" ++
         "Host: api.example.com\r\n" ++
         "Content-Type: application/json\r\n" ++
         "Accept: application/json\r\n" ++
         "Connection: close\r\n" ++
         "Authorization: Bearer sk-123\r\n" ++
         "Content-Length: 7\r\n\r\n" ++
         "{\"a\":1}")) ∧
    buildHttpPostJsonBytes "127.0.0.1:11434" "/v1/chat/completions" ""
      (bytesOfStr "{}") =
      some (bytesOfStr
        ("POST /v1/chat/completions HTTP/1.1\r\n" ++
         "Host: 127.0.0.1:11434\r\n" ++
         "Content-Type: application/json\r\n" ++
         "Accept: application/json\r\n" ++
         "Connection: close\r\n" ++
         "Content-Length: 2\r\n\r\n" ++
         "{}")) := by
  have h7 : u64ToDecBytes 7 = [55] := by with_unfolding_all rfl
  have h2 : u64ToDecBytes 2 = [50] := by with_unfolding_all rfl
  refine ⟨?_, ?_⟩
  · unfold buildHttpPostJsonBytes
    change some (concatByteLists [
        httpPostPrefixBytes, bytesOfStr "/v1/chat/completions",
        httpPostVerHostBytes, bytesOfStr "api.example.com",
        httpPostHeadersBytes,
        concatByteLists [httpAuthBearerBytes, bytesOfStr "sk-123", httpCrLfBytes],
        httpContentLenBytes, u64ToDecBytes 7, httpCrLfCrLfBytes, bytesOfStr "{\"a\":1}"]) = _
    rw [h7, concatByteLists_eq, concatByteLists_eq]
    decide
  · unfold buildHttpPostJsonBytes
    change some (concatByteLists [
        httpPostPrefixBytes, bytesOfStr "/v1/chat/completions",
        httpPostVerHostBytes, bytesOfStr "127.0.0.1:11434",
        httpPostHeadersBytes, [],
        httpContentLenBytes, u64ToDecBytes 2, httpCrLfCrLfBytes, bytesOfStr "{}"]) = _
    rw [h2, concatByteLists_eq]
    decide

/-- RFC 9112 chunked transfer decoding sample: decodes `"5\r\nHello\r\n6\r\n world\r\n0\r\n\r\n"`
(and chunk-extension syntax) to `"Hello world"`. -/
theorem decodeChunkedBodyBytes_sample :
    decodeChunkedBodyBytes (bytesOfStr "5\r\nHello\r\n6\r\n world\r\n0\r\n\r\n") =
      some (bytesOfStr "Hello world") ∧
    decodeChunkedBodyBytes (bytesOfStr "5;ext=1\r\nHello\r\n6\r\n world\r\n0\r\n\r\n") =
      some (bytesOfStr "Hello world") := by
  refine ⟨rfl, rfl⟩

/-- Truncated chunks, missing CRLF terminators, malformed hex sizes, and oversized chunks
(`> 1048576` bytes) all fail closed (`none`). -/
theorem decodeChunkedBodyBytes_rejects_truncated :
    decodeChunkedBodyBytes (bytesOfStr "5\r\nHel") = none ∧
    decodeChunkedBodyBytes (bytesOfStr "5\r\nHello") = none ∧
    decodeChunkedBodyBytes (bytesOfStr "5\r\nHello\r\n") = none ∧
    decodeChunkedBodyBytes (bytesOfStr "5\r\nHello\r\n0\r\n") = none ∧
    decodeChunkedBodyBytes (bytesOfStr "100001\r\nabc") = none ∧
    decodeChunkedBodyBytes (bytesOfStr "zz\r\nabc\r\n0\r\n\r\n") = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- HTTP/1.1 response parser decodes a `Content-Length` response (case-insensitive header name)
with exact `statusCode` and `body`. -/
theorem parseHttpResponseBytes_content_length_sample :
    parseHttpResponseBytes (bytesOfStr
      ("HTTP/1.1 200 OK\r\n" ++
       "content-type: application/json\r\n" ++
       "Content-Length: 11\r\n\r\n" ++
       "Hello world")) =
      some { statusCode := 200, body := bytesOfStr "Hello world" } := by
  rfl

/-- HTTP/1.1 response parser decodes a `Transfer-Encoding: chunked` response (case-insensitive)
with exact `statusCode` and reassembled `body`. -/
theorem parseHttpResponseBytes_chunked_sample :
    parseHttpResponseBytes (bytesOfStr
      ("HTTP/1.1 200 OK\r\n" ++
       "transfer-encoding: Chunked\r\n\r\n" ++
       "5\r\nHello\r\n6\r\n world\r\n0\r\n\r\n")) =
      some { statusCode := 200, body := bytesOfStr "Hello world" } := by
  rfl

/-- HTTP/1.1 response parser fails closed (`none`) on truncated `Content-Length` bodies,
truncated chunked bodies, missing header/body boundary, and invalid HTTP versions/codes. -/
theorem parseHttpResponseBytes_rejects_truncated :
    parseHttpResponseBytes (bytesOfStr
      "HTTP/1.1 200 OK\r\nContent-Length: 20\r\n\r\nshort") = none ∧
    parseHttpResponseBytes (bytesOfStr
      "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nHi") = none ∧
    parseHttpResponseBytes (bytesOfStr
      "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n") = none ∧
    parseHttpResponseBytes (bytesOfStr
      "HTTP/2 200 OK\r\n\r\n") = none ∧
    parseHttpResponseBytes (bytesOfStr
      "HTTP/1.1 999 Bad\r\n\r\n") = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Parses a standard OpenAI text-only `/v1/chat/completions` reply cleanly. -/
theorem parseChatResponse_text_sample :
    parseChatResponse
      ("{\"id\":\"chatcmpl-1\",\"choices\":[{\"index\":0," ++
       "\"message\":{\"role\":\"assistant\",\"content\":\"All checks pass.\"}," ++
       "\"finish_reason\":\"stop\"}]}") =
      some {
        content      := "All checks pass."
        toolCalls    := []
        finishReason := "stop"
      } := by
  rfl

/-- Parses an OpenAI `edit_file` tool-call response (stringified JSON `arguments`) and proves
exact extraction of `callId`, `name = "edit_file"`, `path`, `target`, and `replacement`. -/
theorem parseChatResponse_tool_call_sample :
    ∃ reply tc,
      parseChatResponse
        ("{\"id\":\"chatcmpl-2\",\"choices\":[{\"index\":0," ++
         "\"message\":{\"role\":\"assistant\",\"content\":null," ++
         "\"tool_calls\":[{\"id\":\"call_edit_1\",\"type\":\"function\"," ++
         "\"function\":{\"name\":\"edit_file\"," ++
         "\"arguments\":\"{\\\"path\\\":\\\"src/app.lean\\\"," ++
         "\\\"target\\\":\\\"x = 1\\\",\\\"replacement\\\":\\\"x = 2\\\"}\"}}]}," ++
         "\"finish_reason\":\"tool_calls\"}]}") = some reply ∧
      reply.content = "" ∧
      reply.finishReason = "tool_calls" ∧
      reply.toolCalls = [tc] ∧
      tc.callId = "call_edit_1" ∧
      tc.name = "edit_file" ∧
      tc.argsVal.getStr "path" = some "src/app.lean" ∧
      tc.argsVal.getStr "target" = some "x = 1" ∧
      tc.argsVal.getStr "replacement" = some "x = 2" := by
  let expectedArgs : JsonVal := .jObj [
    ("path", .jStr "src/app.lean"),
    ("target", .jStr "x = 1"),
    ("replacement", .jStr "x = 2")
  ]
  let expectedRaw : String :=
    "{\"path\":\"src/app.lean\",\"target\":\"x = 1\",\"replacement\":\"x = 2\"}"
  let expectedTc : AgentToolCall := {
    callId  := "call_edit_1"
    name    := "edit_file"
    argsVal := expectedArgs
    argsRaw := expectedRaw
  }
  let expectedReply : LlmReply := {
    content      := ""
    toolCalls    := [expectedTc]
    finishReason := "tool_calls"
  }
  exact ⟨expectedReply, expectedTc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Parses an Ollama-style tool-call response where `function.arguments` is a direct JSON object
rather than a JSON-encoded string, populating both `argsVal` and encoded `argsRaw`. -/
theorem parseChatResponse_ollama_obj_args_sample :
    ∃ reply tc,
      parseChatResponse
        ("{\"choices\":[{\"message\":{\"role\":\"assistant\",\"content\":\"\"," ++
         "\"tool_calls\":[{\"id\":\"call_ollama_1\",\"type\":\"function\"," ++
         "\"function\":{\"name\":\"read_file\"," ++
         "\"arguments\":{\"path\":\"README.md\",\"start_line\":1,\"end_line\":20}}}]}," ++
         "\"finish_reason\":\"tool_calls\"}]}") = some reply ∧
      reply.toolCalls = [tc] ∧
      tc.callId = "call_ollama_1" ∧
      tc.name = "read_file" ∧
      tc.argsVal.getStr "path" = some "README.md" ∧
      tc.argsVal.getU64 "start_line" = some 1 ∧
      tc.argsVal.getU64 "end_line" = some 20 ∧
      tc.argsRaw = "{\"path\":\"README.md\",\"start_line\":1,\"end_line\":20}" := by
  let expectedArgs : JsonVal := .jObj [
    ("path", .jStr "README.md"),
    ("start_line", .jInt false 1),
    ("end_line", .jInt false 20)
  ]
  let expectedRaw : String :=
    "{\"path\":\"README.md\",\"start_line\":1,\"end_line\":20}"
  let expectedTc : AgentToolCall := {
    callId  := "call_ollama_1"
    name    := "read_file"
    argsVal := expectedArgs
    argsRaw := expectedRaw
  }
  let expectedReply : LlmReply := {
    content      := ""
    toolCalls    := [expectedTc]
    finishReason := "tool_calls"
  }
  with_unfolding_all
    exact ⟨expectedReply, expectedTc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Malformed JSON inside `function.arguments` (and missing/empty `choices` or malformed
`message`) fails closed with `none`. -/
theorem parseChatResponse_rejects_bad_args_json :
    parseChatResponse
      ("{\"choices\":[{\"message\":{\"role\":\"assistant\",\"content\":null," ++
       "\"tool_calls\":[{\"id\":\"c1\",\"type\":\"function\"," ++
       "\"function\":{\"name\":\"read_file\",\"arguments\":\"{bad json\"}}]}}]}") = none ∧
    parseChatResponse "{\"choices\":[]}" = none ∧
    parseChatResponse "{\"choices\":[{\"message\":\"not-an-object\"}]}" = none ∧
    parseChatResponse "{}" = none := by
  refine ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 16384 in
/-- Round-trip sanity check: the serialized OpenAI `/v1/chat/completions` request payload
(including all 7 tool schemas) parses back cleanly as strict RFC 8259 JSON. -/
theorem buildChatRequestBytes_parses_back :
    (parseJsonBytes
      (buildChatRequestBytes "test-model" [.system "sys", .user "hi"] true)).isSome = true := by
  rfl

end IxOS.AgentProto

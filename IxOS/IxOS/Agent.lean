import IxOS.Fs
import IxOS.Abi
import IxOS.Net
import IxOS.Util.Common
import IxOS.Json
import IxOS.AgentEdit
import IxOS.AgentProto

/-!
# `IxOS.Agent` — 100% Pure-Ix Capability-Confined AI Coding Agent SIP (`IxAgent`)

Implements the autonomous multi-step AI coding agent SIP (`runAgentActor`) in 100% pure Ix,
compiled via `ix-compile` -> `ixcc --ixos` -> `ixos-compile pack` with zero C and zero
`NatLib` runtime dependencies.

## Capability Security & Architecture
- **Zero ambient authority:** `IxAgent` interacts with the workspace exclusively through an
  explicit `DirCap` (`ch0 = fsReq`, `ch1 = fsResp`, typed by `IxOS.Abi.fsReqHash` /
  `fsRespHash`) and reaches its OpenAI-compatible LLM endpoint exclusively through an
  explicit `NetCap` (`ch2 = netReq`, `ch3 = netResp`, typed by `IxOS.Abi.netReqHash` /
  `netRespHash`), discovered at boot via `getBootInfo` (`tag 23`) + `getExtChans` (`tag 39`).
- **Fail-closed path confinement:** Every workspace tool (`list_dir`, `stat_path`, `read_file`,
  `write_file`, `edit_file`, `delete_file`, `search_file`) validates paths with
  `IxOS.AgentEdit.isSafeDirPath` / `isSafeRelPath` BEFORE emitting any `FsReq`, rejecting
  `".."`, absolute paths, NUL/control bytes, and overlong paths before touching `DirCap`.
- **Safe surgical edits:** `edit_file` reads the target file across 4,093-byte `PF_R` chunks,
  runs `IxOS.AgentEdit.applyEdit` in memory, and aborts without issuing any `FsReq.write` if
  the target text is empty, missing, or ambiguous (`replace_all = false`).
- **Multi-chunk I/O & RFC 9112 HTTP/1.1:** Streams arbitrary HTTP POST requests across
  `maxNetChunkBytes` (4,093B) chunks with partial-send + `EAGAIN` retry handling, collects
  full HTTP responses (supporting both `Content-Length` and `Transfer-Encoding: chunked` via
  `IxOS.AgentProto.parseHttpResponseBytes`), and runs bounded autonomous tool loops
  (`maxToolSteps := 16`).
- **Zero tender/Monitor changes:** Uses the existing `IxOS/tender/tender.c` `ixos_actor_entry`
  ABI (`AgentEvent` tags `0..8`, `AgentStep` tags `0..39`) with automatic boundary arena
  reclamation and slab compaction between steps.
-/

set_option autoImplicit false

namespace IxOS.Agent

open IxOS.Fs
open IxOS.Abi
open IxOS.Net
open IxOS.Util
open IxOS.Json
open IxOS.AgentEdit
open IxOS.AgentProto

/-! ## 1. Exact `ixos_actor_entry` Actor ABI (`tags 0..8` / `0..39`) -/

/-- Actor event matching `IxOS/tender/tender.c` `ixos_actor_entry` (`evTag 0..8`). -/
inductive AgentEvent where
  | init                                            -- 0
  | okWord    (val : UInt64)                        -- 1
  | okObj     (obj : FsReq) (info : UInt64)         -- 2
  | err       (code : UInt64)                       -- 3
  | okReply   (rep : FsResp) (info : UInt64)        -- 4
  | okCfg     (cfg : StreamConfig) (info : UInt64)  -- 5
  | okBytes   (bs : ByteArray) (info : UInt64)      -- 6
  | okCatResp (resp : CatalogResp) (info : UInt64)  -- 7
  | okNetResp (rep : NetResp) (info : UInt64)       -- 8

/-- Actor step matching `IxOS/tender/tender.c` `ixos_actor_entry` (`tag 0..39` in exact
constructor order; matches `IxOS.Shell.ExtendedActorStep S FsReq FsResp NetReq`). -/
inductive AgentStep (S : Type) where
  | exit              (code : UInt64)                                                           -- 0
  | yield             (next : S)                                                                -- 1
  | log               (code v0 v1 : UInt64) (next : S)                                          -- 2
  | sendFrozen        (chanIdx : UInt64) (val : FsReq) (next : S)                               -- 3
  | sendOwned         (chanIdx : UInt64) (val : FsReq) (next : S)                               -- 4
  | recv              (chanIdx : UInt64) (next : S)                                             -- 5
  | callWord          (slotIdx arg retOwned : UInt64) (next : S)                                -- 6
  | callFrozen        (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)          -- 7
  | callOwned         (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)          -- 8
  | sendStream        (chanIdx : UInt64) (val : NetReq) (next : S)                              -- 9
  | consoleReadLine   (next : S)                                                                -- 10
  | consoleWrite      (text : String) (next : S)                                                -- 11
  | lookupEntry       (target : Hash256) (next : S)                                             -- 12
  | readStoreChunk    (name : String) (offset : UInt64) (next : S)                              -- 13
  | loadCodeChunks    (chunks : List ByteArray) (next : S)                                      -- 14
  | openChan          (typeHash : Hash256) (cap : UInt64) (next : S)                            -- 15
  | killSip           (sid : UInt64) (next : S)                                                 -- 16
  | spawnTyped        (target : Hash256) (args : List DynSpawnArg) (next : S)                   -- 17
  | callPureFrozen    (target argType retType : Hash256) (val : FsResp) (next : S)              -- 18
  | sendChan          (cid : UInt64) (typeHash : Hash256) (val : NetReq) (next : S)             -- 19
  | recvChan          (cid : UInt64) (typeHash : Hash256) (evTag : UInt64) (next : S)           -- 20
  | spawnRaw          (target : Hash256) (a0 a1 a2 : UInt64) (next : S)                         -- 21
  | sendCatChan       (cid : UInt64) (typeHash : Hash256) (val : CatalogReq) (next : S)         -- 22
  | getBootInfo       (next : S)                                                                -- 23
  | stageCodeChunk    (chunk : ByteArray) (flags : UInt64) (next : S)                           -- 24
  | dropCaps          (mask : UInt64) (next : S)                                                -- 25
  | queryMonitorStats (next : S)                                                                -- 26
  | spawnTypedCaps    (target : Hash256) (capMask : UInt64) (args : List DynSpawnArg) (next : S) -- 27
  | recvAnyChan       (cids : List UInt64) (typeHash : Hash256) (evTag : UInt64) (next : S)     -- 28
  | openChanPeer      (viaCid senderIsCaller : UInt64) (typeHash : Hash256) (cap : UInt64)
                      (next : S)                                                                -- 29
  | freezeVal         (typeHash : Hash256) (val : FsReq) (next : S)                             -- 30
  | hostFsStat        (path : String) (next : S)                                                -- 31
  | hostFsRead        (path : String) (offset len : UInt64) (next : S)                          -- 32
  | hostFsWrite       (path : String) (offset flags : UInt64) (data : ByteArray) (next : S)     -- 33
  | hostFsReaddir     (path : String) (next : S)                                                -- 34
  | hostFsMkdir       (path : String) (next : S)                                                -- 35
  | hostFsUnlink      (path : String) (isDir : UInt64) (next : S)                               -- 36
  | hostFsRename      (oldPath newPath : String) (next : S)                                     -- 37
  | getChanId         (idx : UInt64) (next : S)                                                 -- 38
  | getExtChans       (next : S)                                                                -- 39

/-! ## 2. Configuration Constants & Zero-`NatLib` Helpers -/

def defaultLlmPort     : UInt64 := 8080
def defaultModel       : String := "ixos-agent"
def defaultApiPath     : String := "/v1/chat/completions"
def maxToolSteps       : UInt64 := 16
def maxReadFileBytes   : UInt64 := 65536
def maxHttpRespBytes   : UInt64 := 131072
def maxToolOutputBytes : UInt64 := 16384
def maxConnectRetries  : UInt64 := 400
def maxNetPollRetries  : UInt64 := 4000

def agentSystemPrompt : String :=
  "You are IxAgent, a capability-confined AI coding agent running natively inside IxOS. " ++
  "Use the provided workspace tools to inspect and edit files cleanly."

private def concatBytesRev (accRev : List UInt8) : List (List UInt8) → List UInt8
  | [] => revAcc [] accRev
  | xs :: rest => concatBytesRev (revAcc accRev xs) rest

private def concatStrsRev (accRev : List UInt8) : List String → String
  | [] => bytesToString (revAcc [] accRev)
  | s :: rest => concatStrsRev (revAcc accRev (bytesOfStr s)) rest

/-- Zero-`NatLib` string concatenation preserving valid UTF-8. -/
def strCat (parts : List String) : String :=
  concatStrsRev [] parts

/-- Zero-`NatLib` decimal formatting of `UInt64`. -/
def decStr (n : UInt64) : String :=
  strOfBytes (u64ToDecBytes n)

/-- Split off up to `rem` leading bytes from `xs`, accumulating reversed prefix in `accRev`.
Returns `(chunk, rest)` where `accRev.reverse ++ xs = chunk ++ rest`. Zero `NatLib`. -/
def takeChunkGo (rem : UInt64) (accRev : List UInt8) : List UInt8 → List UInt8 × List UInt8
  | [] => (revAcc [] accRev, [])
  | b :: rest =>
    if u64Eq rem 0 then (revAcc [] accRev, b :: rest)
    else takeChunkGo (rem - 1) (b :: accRev) rest

/-- Split at most `maxLen` leading bytes from `xs` into `(chunk, rest)`. Zero `NatLib`. -/
def takeChunk (maxLen : UInt64) (xs : List UInt8) : List UInt8 × List UInt8 :=
  takeChunkGo maxLen [] xs

/-- Drop up to `n` leading bytes from `xs` (zero `NatLib`). -/
def dropBytesU64 (n : UInt64) : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if u64Eq n 0 then b :: rest else dropBytesU64 (n - 1) rest

private def dropLeadingSpace : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isSpaceByte b then dropLeadingSpace rest else b :: rest

/-- Trim leading and trailing ASCII whitespace from a byte list (zero `NatLib`). -/
def trimAsciiBytes (bs : List UInt8) : List UInt8 :=
  revAcc [] (dropLeadingSpace (revAcc [] (dropLeadingSpace bs)))

private def splitWordGo (accRev : List UInt8) : List UInt8 → List UInt8 × List UInt8
  | [] => (revAcc [] accRev, [])
  | b :: rest =>
    if isSpaceByte b then (revAcc [] accRev, dropLeadingSpace rest)
    else splitWordGo (b :: accRev) rest

/-- Split the first whitespace-delimited token from `bs`, trimming leading spaces on the tail. -/
def splitFirstWord (bs : List UInt8) : List UInt8 × List UInt8 :=
  splitWordGo [] (dropLeadingSpace bs)

/-- Truncate a UTF-8/ASCII string cleanly if its byte length exceeds `maxBytes`. Zero `NatLib`. -/
def truncateText (maxBytes : UInt64) (s : String) : String :=
  let bs := bytesOfStr s
  let (head, rem) := takeChunk maxBytes bs
  match rem with
  | [] => s
  | _ :: _ =>
    bytesToString (concatBytesRev [] [head, bytesOfStr "\n...[truncated]"])

private def previewLineGo (rem : UInt64) (accRev : List UInt8) : List UInt8 → List UInt8
  | [] => revAcc [] accRev
  | b :: rest =>
    if u64Eq rem 0 then
      revAcc [] ((46 : UInt8) :: (46 : UInt8) :: (46 : UInt8) :: accRev)
    else if u8Eq b 10 || u8Eq b 13 then
      match rest with
      | [] => revAcc [] accRev
      | _ :: _ => revAcc [] ((46 : UInt8) :: (46 : UInt8) :: (46 : UInt8) :: accRev)
    else
      previewLineGo (rem - 1) (b :: accRev) rest

/-- Compact single-line console preview of a tool result (capped at `100` bytes). Zero `NatLib`. -/
def previewSingleLine (s : String) : String :=
  bytesToString (previewLineGo 100 [] (bytesOfStr s))

/-- Format a positive POSIX errno into a concise symbolic diagnostic (zero `NatLib`). -/
def formatErrno (e : UInt64) : String :=
  if u64Eq e 1 then "EPERM (1)"
  else if u64Eq e 2 then "ENOENT (2)"
  else if u64Eq e 11 then "EAGAIN (11)"
  else if u64Eq e 12 then "ENOMEM (12)"
  else if u64Eq e 13 then "EACCES (13)"
  else if u64Eq e 17 then "EEXIST (17)"
  else if u64Eq e 20 then "ENOTDIR (20)"
  else if u64Eq e 21 then "EISDIR (21)"
  else if u64Eq e 22 then "EINVAL (22)"
  else if u64Eq e 30 then "EROFS (30)"
  else if u64Eq e 104 then "ECONNRESET (104)"
  else if u64Eq e 110 then "ETIMEDOUT (110)"
  else if u64Eq e 111 then "ECONNREFUSED (111)"
  else strCat ["errno=", decStr e]

private def optU64Or (o : Option UInt64) (d : UInt64) : UInt64 :=
  match o with
  | some v => v
  | none => d

private def optBoolOr (o : Option Bool) (d : Bool) : Bool :=
  match o with
  | some v => v
  | none => d

/-! ## 3. Agent State Machine Types -/

/-- Persistent agent session configuration, capability handles, and conversation transcript. -/
structure AgentCtx where
  fsReqCid   : UInt64
  fsRespCid  : UInt64
  netReqCid  : UInt64
  netRespCid : UInt64
  hasNet     : Bool
  account    : UInt64
  llmPort    : UInt64
  llmModel   : String
  llmPath    : String
  apiKey     : String
  history    : List AgentMsg

/-- Boot discovery phases (`getBootInfo` -> `getExtChans`). -/
inductive BootPhase where
  | waitInfo
  | waitExt (fsReq fsResp acc : UInt64)

/-- Multi-chunk HTTP/1.1 request/response transport phases over `NetCap`. -/
inductive HttpPhase where
  | connect      (reqBytes : List UInt8) (retries stepCount : UInt64)
  | connectYield (reqBytes : List UInt8) (retries stepCount : UInt64)
  | send         (sockId : UInt64) (cur : ByteArray) (rem : List UInt8) (retries stepCount : UInt64)
  | sendYield    (sockId : UInt64) (cur : ByteArray) (rem : List UInt8) (retries stepCount : UInt64)
  | recv         (sockId totalBytes retries stepCount : UInt64) (accRev : List UInt8)
  | recvYield    (sockId totalBytes retries stepCount : UInt64) (accRev : List UInt8)
  | close        (errCode stepCount : UInt64) (rawRespRev : List UInt8)

/-- Continuation after multi-chunk `FsReq.read` finishes for a tool call. -/
inductive ReadPurpose where
  | toolRead   (startLine endLine : UInt64)
  | toolSearch (pattern : String)
  | toolEdit   (path target replacement : String) (replaceAll : Bool)

/-- Multi-chunk `DirCap` filesystem phases for an active tool invocation. -/
inductive ToolFsPhase where
  | listDir
  | statPath
  | readChunk  (path : String) (offset : UInt64) (accRev : List UInt8) (purpose : ReadPurpose)
  | writeChunk (path : String) (offset writtenTotal : UInt64) (isFirst : Bool)
               (rem : List UInt8) (summaryPrefix : String)
  | deleteFile (path : String)

/-- Continuation after `consoleWrite` completes. -/
inductive WriteNext where
  | toPrompt
  | startLlm  (stepCount : UInt64)
  | nextTool  (pending : List AgentToolCall) (stepCount : UInt64)
  | shutdownFs
  | shutdownNet
  | exitZero

/-- Complete actor state for `runAgentActor`.
Constructor 0 MUST remain nullary (`bootInit`) to match `ixos_actor_entry`'s initial
`state_word = 1ULL`. -/
inductive AgentState where
  | bootInit
  | boot           (bp : BootPhase)
  | prompt         (ctx : AgentCtx)
  | promptWait     (ctx : AgentCtx)
  | waitLine       (ctx : AgentCtx)
  | writeThen      (ctx : AgentCtx) (next : WriteNext)
  | netRpc         (ctx : AgentCtx) (sent : Bool) (hp : HttpPhase)
  | httpYield      (ctx : AgentCtx) (hp : HttpPhase)
  | toolFsRpc      (ctx : AgentCtx) (sent : Bool) (tc : AgentToolCall)
                   (rest : List AgentToolCall) (stepCount : UInt64) (tfp : ToolFsPhase)
  | shutdownFsRpc  (ctx : AgentCtx) (sent : Bool)
  | shutdownNetRpc (ctx : AgentCtx) (sent : Bool)

/-! ## 4. Pure-Ix Actor Transitions (Zero `NatLib`) -/

/-- Structural no-inline guard token matching `IxOS.Shell.Step2` so `IxCC`'s `SmallInline`
keeps phase handlers out-of-line in compact CFGs (fast IRC register allocation & small `.o`). -/
private inductive Step2 where
  | stop
  | go (tag : UInt64) (next : Step2)

/-- Non-tail barrier on `AgentStep AgentState` paired with `Step2`. -/
private def forceStep (r : AgentStep AgentState) : AgentStep AgentState :=
  match r with
  | AgentStep.exit c => AgentStep.exit (c ^^^ 1)
  | x => x

private def sayThenGo (f : Step2) (ctx : AgentCtx) (msg : String) (next : WriteNext) :
    AgentStep AgentState :=
  match f with
  | Step2.stop => AgentStep.consoleWrite msg (AgentState.writeThen ctx next)
  | Step2.go _ s => forceStep (sayThenGo s ctx msg next)

private def sayThen (ctx : AgentCtx) (msg : String) (next : WriteNext) : AgentStep AgentState :=
  sayThenGo Step2.stop ctx msg next

private def sayPrompt (ctx : AgentCtx) (msg : String) : AgentStep AgentState :=
  sayThen ctx msg WriteNext.toPrompt

private def sendFsToolGo (f : Step2) (ctx : AgentCtx) (tc : AgentToolCall)
    (rest : List AgentToolCall) (stepCount : UInt64) (req : FsReq) (tfp : ToolFsPhase) :
    AgentStep AgentState :=
  match f with
  | Step2.stop =>
    AgentStep.sendFrozen 0 req (AgentState.toolFsRpc ctx false tc rest stepCount tfp)
  | Step2.go _ s => forceStep (sendFsToolGo s ctx tc rest stepCount req tfp)

private def sendFsTool (ctx : AgentCtx) (tc : AgentToolCall) (rest : List AgentToolCall)
    (stepCount : UInt64) (req : FsReq) (tfp : ToolFsPhase) : AgentStep AgentState :=
  sendFsToolGo Step2.stop ctx tc rest stepCount req tfp

private def sendNetHttpGo (f : Step2) (ctx : AgentCtx) (req : NetReq) (hp : HttpPhase) :
    AgentStep AgentState :=
  match f with
  | Step2.stop => AgentStep.sendChan ctx.netReqCid netReqHash req (AgentState.netRpc ctx false hp)
  | Step2.go _ s => forceStep (sendNetHttpGo s ctx req hp)

private def sendNetHttp (ctx : AgentCtx) (req : NetReq) (hp : HttpPhase) : AgentStep AgentState :=
  sendNetHttpGo Step2.stop ctx req hp

private def finishToolResultGo (f : Step2) (ctx : AgentCtx) (tc : AgentToolCall)
    (rest : List AgentToolCall) (stepCount : UInt64) (resultText : String) :
    AgentStep AgentState :=
  match f with
  | Step2.stop =>
    let bounded := truncateText maxToolOutputBytes resultText
    let ctx' := { ctx with history := listApp ctx.history [AgentMsg.tool tc.callId tc.name bounded] }
    let traceLine := strCat ["[tool] ", tc.name, " -> ", previewSingleLine bounded, "\n"]
    match rest with
    | [] => sayThen ctx' traceLine (WriteNext.startLlm stepCount)
    | _ :: _ => sayThen ctx' traceLine (WriteNext.nextTool rest stepCount)
  | Step2.go _ s => forceStep (finishToolResultGo s ctx tc rest stepCount resultText)

/-- Record a tool call result in `ctx.history`, log a concise trace line, and continue to
the next queued tool call or the next autonomous LLM reasoning turn. -/
def finishToolResult (ctx : AgentCtx) (tc : AgentToolCall) (rest : List AgentToolCall)
    (stepCount : UInt64) (resultText : String) : AgentStep AgentState :=
  finishToolResultGo Step2.stop ctx tc rest stepCount resultText

/-- Begin an atomic (<= 4093B) or multi-chunk (> 4093B) `DirCap` write for a tool call. -/
private def startToolWriteGo (f : Step2) (ctx : AgentCtx) (tc : AgentToolCall)
    (rest : List AgentToolCall) (stepCount : UInt64) (path : String) (payload : List UInt8)
    (summaryPrefix : String) : AgentStep AgentState :=
  match f with
  | Step2.stop =>
    let (chunk, rem) := takeChunk maxChunkBytes payload
    let ba := ByteArray.mk chunk.toArray
    let req :=
      match rem with
      | [] => DirCap.writeAtomicReq path ba
      | _ :: _ => DirCap.writeChunkReq path 0 ba true
    sendFsTool ctx tc rest stepCount req (ToolFsPhase.writeChunk path 0 0 true rem summaryPrefix)
  | Step2.go _ s => forceStep (startToolWriteGo s ctx tc rest stepCount path payload summaryPrefix)

private def startToolWrite (ctx : AgentCtx) (tc : AgentToolCall) (rest : List AgentToolCall)
    (stepCount : UInt64) (path : String) (payload : List UInt8) (summaryPrefix : String) :
    AgentStep AgentState :=
  startToolWriteGo Step2.stop ctx tc rest stepCount path payload summaryPrefix

private def dispatchToolGo (f : Step2) (ctx : AgentCtx) (tc : AgentToolCall)
    (rest : List AgentToolCall) (stepCount : UInt64) : AgentStep AgentState :=
  match f with
  | Step2.stop =>
    if strEq tc.name "list_dir" then
      let path :=
        match tc.argsVal.getStr "path" with
        | some p =>
          match bytesOfStr p with
          | [] => "."
          | _ :: _ => p
        | none => "."
      if !isSafeDirPath path then
        finishToolResult ctx tc rest stepCount
          (strCat ["error: rejected unsafe directory path '", path, "'"])
      else
        sendFsTool ctx tc rest stepCount (DirCap.readdirReq path) ToolFsPhase.listDir
    else if strEq tc.name "stat_path" then
      match tc.argsVal.getStr "path" with
      | none => finishToolResult ctx tc rest stepCount "error: stat_path requires string 'path'"
      | some path =>
        if !isSafeRelPath path then
          finishToolResult ctx tc rest stepCount
            (strCat ["error: rejected unsafe path '", path, "'"])
        else
          sendFsTool ctx tc rest stepCount (DirCap.statReq path) ToolFsPhase.statPath
    else if strEq tc.name "read_file" then
      match tc.argsVal.getStr "path" with
      | none => finishToolResult ctx tc rest stepCount "error: read_file requires string 'path'"
      | some path =>
        if !isSafeRelPath path then
          finishToolResult ctx tc rest stepCount
            (strCat ["error: rejected unsafe path '", path, "'"])
        else
          let startLine := optU64Or (tc.argsVal.getU64 "start_line") 0
          let endLine   := optU64Or (tc.argsVal.getU64 "end_line") 0
          sendFsTool ctx tc rest stepCount (DirCap.readReq path 0 maxChunkBytes)
            (ToolFsPhase.readChunk path 0 [] (ReadPurpose.toolRead startLine endLine))
    else if strEq tc.name "write_file" then
      match tc.argsVal.getStr "path", tc.argsVal.getStr "content" with
      | some path, some content =>
        if !isSafeRelPath path then
          finishToolResult ctx tc rest stepCount
            (strCat ["error: rejected unsafe path '", path, "'"])
        else
          startToolWrite ctx tc rest stepCount path (bytesOfStr content)
            (strCat ["wrote ", path, " ("])
      | _, _ =>
        finishToolResult ctx tc rest stepCount
          "error: write_file requires string 'path' and string 'content'"
    else if strEq tc.name "edit_file" then
      match tc.argsVal.getStr "path", tc.argsVal.getStr "target", tc.argsVal.getStr "replacement" with
      | some path, some target, some replacement =>
        if !isSafeRelPath path then
          finishToolResult ctx tc rest stepCount
            (strCat ["error: rejected unsafe path '", path, "'"])
        else
          let replaceAll := optBoolOr (tc.argsVal.getBool "replace_all") false
          sendFsTool ctx tc rest stepCount (DirCap.readReq path 0 maxChunkBytes)
            (ToolFsPhase.readChunk path 0 []
              (ReadPurpose.toolEdit path target replacement replaceAll))
      | _, _, _ =>
        finishToolResult ctx tc rest stepCount
          "error: edit_file requires string 'path', 'target', and 'replacement'"
    else if strEq tc.name "delete_file" then
      match tc.argsVal.getStr "path" with
      | none => finishToolResult ctx tc rest stepCount "error: delete_file requires string 'path'"
      | some path =>
        if !isSafeRelPath path then
          finishToolResult ctx tc rest stepCount
            (strCat ["error: rejected unsafe path '", path, "'"])
        else
          sendFsTool ctx tc rest stepCount (DirCap.unlinkFileReq path) (ToolFsPhase.deleteFile path)
    else if strEq tc.name "search_file" then
      match tc.argsVal.getStr "path", tc.argsVal.getStr "pattern" with
      | some path, some pattern =>
        if !isSafeRelPath path then
          finishToolResult ctx tc rest stepCount
            (strCat ["error: rejected unsafe path '", path, "'"])
        else
          sendFsTool ctx tc rest stepCount (DirCap.readReq path 0 maxChunkBytes)
            (ToolFsPhase.readChunk path 0 [] (ReadPurpose.toolSearch pattern))
      | _, _ =>
        finishToolResult ctx tc rest stepCount
          "error: search_file requires string 'path' and string 'pattern'"
    else
      finishToolResult ctx tc rest stepCount (strCat ["error: unknown tool '", tc.name, "'"])
  | Step2.go _ s => forceStep (dispatchToolGo s ctx tc rest stepCount)

/-- Dispatch one parsed `AgentToolCall` through capability-confined `DirCap` tools.
Validates all paths with `isSafeDirPath` / `isSafeRelPath` BEFORE sending any `FsReq`. -/
def dispatchTool (ctx : AgentCtx) (tc : AgentToolCall) (rest : List AgentToolCall)
    (stepCount : UInt64) : AgentStep AgentState :=
  dispatchToolGo Step2.stop ctx tc rest stepCount

private def finishReadToolGo (f : Step2) (ctx : AgentCtx) (tc : AgentToolCall)
    (rest : List AgentToolCall) (stepCount : UInt64) (fileBytes : List UInt8)
    (purpose : ReadPurpose) : AgentStep AgentState :=
  match f with
  | Step2.stop =>
    let text := bytesToString fileBytes
    match purpose with
    | ReadPurpose.toolRead startLine endLine =>
      let out :=
        if u64Eq startLine 0 && u64Eq endLine 0 then
          text
        else
          let sliced := sliceLines text startLine endLine
          match bytesOfStr sliced with
          | [] => "(empty range)"
          | _ :: _ => sliced
      finishToolResult ctx tc rest stepCount out
    | ReadPurpose.toolSearch pattern =>
      let hits := grepLines text pattern 50
      let out :=
        match bytesOfStr hits with
        | [] => "(no matches)"
        | _ :: _ => hits
      finishToolResult ctx tc rest stepCount out
    | ReadPurpose.toolEdit path target replacement replaceAll =>
      match applyEdit text target replacement replaceAll with
      | .error e =>
        finishToolResult ctx tc rest stepCount e.toMessage
      | .ok updated =>
        let diff := formatLineDiff text updated 40
        let prefixMsg :=
          match bytesOfStr diff with
          | [] => strCat ["edited ", path, " ("]
          | _ :: _ => strCat ["edited ", path, "\n", diff, "written ("]
        startToolWrite ctx tc rest stepCount path (bytesOfStr updated) prefixMsg
  | Step2.go _ s => forceStep (finishReadToolGo s ctx tc rest stepCount fileBytes purpose)

/-- Complete a multi-chunk file read according to `ReadPurpose` (`read_file`, `search_file`,
or `edit_file`). For `edit_file`, fails closed via `AgentEdit.applyEdit` WITHOUT emitting any
`FsReq.write` when the target is empty, missing, or ambiguous. -/
def finishReadTool (ctx : AgentCtx) (tc : AgentToolCall) (rest : List AgentToolCall)
    (stepCount : UInt64) (fileBytes : List UInt8) (purpose : ReadPurpose) :
    AgentStep AgentState :=
  finishReadToolGo Step2.stop ctx tc rest stepCount fileBytes purpose

/-- Handle one `FsResp` received during a tool call's `DirCap` state machine. -/
private def handleToolFsRespGo (f : Step2) (ctx : AgentCtx) (tc : AgentToolCall)
    (rest : List AgentToolCall) (stepCount : UInt64) (tfp : ToolFsPhase) (resp : FsResp) :
    AgentStep AgentState :=
  match f with
  | Step2.stop =>
    match tfp with
    | ToolFsPhase.listDir =>
      match resp with
      | FsResp.okBytes _ _ data =>
        let bs := data.data.toList
        let out :=
          match bs with
          | [] => "(empty directory)"
          | _ :: _ => bytesToString bs
        finishToolResult ctx tc rest stepCount out
      | FsResp.err e =>
        finishToolResult ctx tc rest stepCount (strCat ["fs error: ", formatErrno e])
      | _ =>
        finishToolResult ctx tc rest stepCount "fs error: unexpected response to list_dir"
    | ToolFsPhase.statPath =>
      match resp with
      | FsResp.okStat kind size mtime =>
        let kindStr :=
          if u64Eq kind kindFile then "file"
          else if u64Eq kind kindDir then "dir"
          else "other"
        finishToolResult ctx tc rest stepCount
          (strCat ["kind=", kindStr, " size=", decStr size, " mtime=", decStr mtime])
      | FsResp.err e =>
        finishToolResult ctx tc rest stepCount (strCat ["fs error: ", formatErrno e])
      | _ =>
        finishToolResult ctx tc rest stepCount "fs error: unexpected response to stat_path"
    | ToolFsPhase.readChunk path offset accRev purpose =>
      match resp with
      | FsResp.okBytes totalSize _ data =>
        let chunk := data.data.toList
        let gotLen := listLenU64 chunk
        let accRev' := revAcc accRev chunk
        let nextOff := offset + gotLen
        if u64Eq gotLen 0 || u64Lt gotLen maxChunkBytes ||
           !u64Lt nextOff totalSize || !u64Lt nextOff maxReadFileBytes then
          finishReadTool ctx tc rest stepCount (revAcc [] accRev') purpose
        else
          sendFsTool ctx tc rest stepCount (DirCap.readReq path nextOff maxChunkBytes)
            (ToolFsPhase.readChunk path nextOff accRev' purpose)
      | FsResp.err e =>
        finishToolResult ctx tc rest stepCount (strCat ["fs error: ", formatErrno e])
      | _ =>
        finishToolResult ctx tc rest stepCount "fs error: unexpected response to read"
    | ToolFsPhase.writeChunk path offset writtenTotal _ rem summaryPrefix =>
      match resp with
      | FsResp.okWrite n =>
        let written' := writtenTotal + n
        let nextOff  := offset + n
        match rem with
        | [] =>
          finishToolResult ctx tc rest stepCount
            (strCat [summaryPrefix, decStr written', " bytes)"])
        | _ :: _ =>
          let (chunk, rem') := takeChunk maxChunkBytes rem
          let ba := ByteArray.mk chunk.toArray
          sendFsTool ctx tc rest stepCount (DirCap.writeChunkReq path nextOff ba false)
            (ToolFsPhase.writeChunk path nextOff written' false rem' summaryPrefix)
      | FsResp.err e =>
        finishToolResult ctx tc rest stepCount (strCat ["fs error: ", formatErrno e])
      | _ =>
        finishToolResult ctx tc rest stepCount "fs error: unexpected response to write"
    | ToolFsPhase.deleteFile path =>
      match resp with
      | FsResp.okUnit _ =>
        finishToolResult ctx tc rest stepCount (strCat ["deleted ", path])
      | FsResp.err e =>
        finishToolResult ctx tc rest stepCount (strCat ["fs error: ", formatErrno e])
      | _ =>
        finishToolResult ctx tc rest stepCount "fs error: unexpected response to delete_file"
  | Step2.go _ s => forceStep (handleToolFsRespGo s ctx tc rest stepCount tfp resp)

private def handleToolFsResp (ctx : AgentCtx) (tc : AgentToolCall) (rest : List AgentToolCall)
    (stepCount : UInt64) (tfp : ToolFsPhase) (resp : FsResp) : AgentStep AgentState :=
  handleToolFsRespGo Step2.stop ctx tc rest stepCount tfp resp

private def startLlmRequestGo (f : Step2) (ctx : AgentCtx) (stepCount : UInt64) :
    AgentStep AgentState :=
  match f with
  | Step2.stop =>
    if !ctx.hasNet then
      sayPrompt ctx "[error] no NetCap bound; cannot contact LLM gateway\n"
    else
      let bodyBytes := buildChatRequestBytes ctx.llmModel ctx.history true
      let host := strCat ["127.0.0.1:", decStr ctx.llmPort]
      match buildHttpPostJsonBytes host ctx.llmPath ctx.apiKey bodyBytes with
      | none =>
        sayPrompt ctx "[error] rejected invalid HTTP request parameters\n"
      | some reqBytes =>
        sendNetHttp ctx (NetCap.tcpConnectReq ipv4Loopback ctx.llmPort)
          (HttpPhase.connect reqBytes 0 stepCount)
  | Step2.go _ s => forceStep (startLlmRequestGo s ctx stepCount)

/-- Start one HTTP/1.1 `POST` `/v1/chat/completions` round-trip over `NetCap`. -/
def startLlmRequest (ctx : AgentCtx) (stepCount : UInt64) : AgentStep AgentState :=
  startLlmRequestGo Step2.stop ctx stepCount

/-- Decode the completed HTTP response + OpenAI JSON chat reply and either print the final
assistant response or begin executing the requested workspace tool calls. -/
private def handleCompletedHttpGo (f : Step2) (ctx : AgentCtx) (errCode stepCount : UInt64)
    (rawRespRev : List UInt8) : AgentStep AgentState :=
  match f with
  | Step2.stop =>
    if !u64Eq errCode 0 then
      sayPrompt ctx (strCat ["[error] LLM HTTP transport failed: ", formatErrno errCode, "\n"])
    else
      match parseHttpResponseBytes (revAcc [] rawRespRev) with
      | none =>
        sayPrompt ctx "[error] malformed HTTP response from LLM gateway\n"
      | some httpResp =>
        if !u64Eq httpResp.statusCode 200 then
          let preview := previewSingleLine (bytesToString httpResp.body)
          sayPrompt ctx (strCat ["[error] LLM HTTP status ", decStr httpResp.statusCode, ": ", preview, "\n"])
        else
          match parseChatResponseBytes httpResp.body with
          | none =>
            sayPrompt ctx "[error] malformed OpenAI JSON chat response\n"
          | some reply =>
            let ctx' :=
              { ctx with history := listApp ctx.history [AgentMsg.assistant reply.content reply.toolCalls] }
            match reply.toolCalls with
            | [] =>
              sayPrompt ctx' (strCat ["[assistant] ", reply.content, "\n"])
            | tc :: more =>
              if !u64Lt stepCount maxToolSteps then
                sayPrompt ctx' "[error] max tool steps reached (16); stopping turn\n"
              else
                let nextStep := stepCount + 1
                match bytesOfStr reply.content with
                | [] => dispatchTool ctx' tc more nextStep
                | _ :: _ =>
                  sayThen ctx' (strCat ["[assistant] ", reply.content, "\n"])
                    (WriteNext.nextTool (tc :: more) nextStep)
  | Step2.go _ s => forceStep (handleCompletedHttpGo s ctx errCode stepCount rawRespRev)

private def handleCompletedHttp (ctx : AgentCtx) (errCode stepCount : UInt64)
    (rawRespRev : List UInt8) : AgentStep AgentState :=
  handleCompletedHttpGo Step2.stop ctx errCode stepCount rawRespRev

/-- Advance the multi-chunk HTTP/1.1 transport state machine upon receiving a `NetResp`. -/
private def handleHttpNetRespGo (f : Step2) (ctx : AgentCtx) (hp : HttpPhase) (resp : NetResp) :
    AgentStep AgentState :=
  match f with
  | Step2.stop =>
    match hp with
    | HttpPhase.connect reqBytes retries stepCount =>
      match resp with
      | NetResp.okSocket sockId _ _ =>
        let (chunk, rem) := takeChunk maxNetChunkBytes reqBytes
        let cur := ByteArray.mk chunk.toArray
        sendNetHttp ctx (NetCap.sendReq sockId cur)
          (HttpPhase.send sockId cur rem 0 stepCount)
      | NetResp.err e =>
        if (u64Eq e IxOS.Net.errConnRefused || u64Eq e IxOS.Net.errAgain) &&
           u64Lt retries maxConnectRetries then
          AgentStep.yield (AgentState.httpYield ctx
            (HttpPhase.connectYield reqBytes (retries + 1) stepCount))
        else
          sayPrompt ctx (strCat ["[error] TCP connect to LLM failed: ", formatErrno e, "\n"])
      | _ =>
        sayPrompt ctx "[error] unexpected NetResp on connect\n"
    | HttpPhase.send sockId cur rem retries stepCount =>
      match resp with
      | NetResp.okSent n =>
        let curLen := listLenU64 cur.data.toList
        if u64Lt n curLen then
          let cur' := ByteArray.mk (dropBytesU64 n cur.data.toList).toArray
          AgentStep.yield (AgentState.httpYield ctx
            (HttpPhase.sendYield sockId cur' rem 0 stepCount))
        else
          match rem with
          | [] =>
            sendNetHttp ctx (NetCap.recvReq sockId maxNetChunkBytes)
              (HttpPhase.recv sockId 0 0 stepCount [])
          | _ :: _ =>
            let (chunk, rem') := takeChunk maxNetChunkBytes rem
            let cur' := ByteArray.mk chunk.toArray
            sendNetHttp ctx (NetCap.sendReq sockId cur')
              (HttpPhase.send sockId cur' rem' 0 stepCount)
      | NetResp.err e =>
        if u64Eq e IxOS.Net.errAgain && u64Lt retries maxNetPollRetries then
          AgentStep.yield (AgentState.httpYield ctx
            (HttpPhase.sendYield sockId cur rem (retries + 1) stepCount))
        else
          sendNetHttp ctx (NetCap.closeReq sockId) (HttpPhase.close e stepCount [])
      | _ =>
        sendNetHttp ctx (NetCap.closeReq sockId) (HttpPhase.close IxOS.Net.errInval stepCount [])
    | HttpPhase.recv sockId totalBytes retries stepCount accRev =>
      match resp with
      | NetResp.okBytes eof data =>
        let bs := data.data.toList
        let got := listLenU64 bs
        if u64Eq got 0 then
          if !u64Eq eof 0 then
            sendNetHttp ctx (NetCap.closeReq sockId) (HttpPhase.close 0 stepCount accRev)
          else if u64Lt retries maxNetPollRetries then
            AgentStep.yield (AgentState.httpYield ctx
              (HttpPhase.recvYield sockId totalBytes (retries + 1) stepCount accRev))
          else
            sendNetHttp ctx (NetCap.closeReq sockId) (HttpPhase.close 110 stepCount accRev)
        else
          let accRev' := revAcc accRev bs
          let total'  := totalBytes + got
          if !u64Eq eof 0 || !u64Lt total' maxHttpRespBytes then
            sendNetHttp ctx (NetCap.closeReq sockId) (HttpPhase.close 0 stepCount accRev')
          else
            sendNetHttp ctx (NetCap.recvReq sockId maxNetChunkBytes)
              (HttpPhase.recv sockId total' 0 stepCount accRev')
      | NetResp.err e =>
        if u64Eq e IxOS.Net.errAgain && u64Lt retries maxNetPollRetries then
          AgentStep.yield (AgentState.httpYield ctx
            (HttpPhase.recvYield sockId totalBytes (retries + 1) stepCount accRev))
        else if u64Eq e IxOS.Net.errConnReset then
          match accRev with
          | [] => sendNetHttp ctx (NetCap.closeReq sockId) (HttpPhase.close e stepCount [])
          | _ :: _ => sendNetHttp ctx (NetCap.closeReq sockId) (HttpPhase.close 0 stepCount accRev)
        else
          sendNetHttp ctx (NetCap.closeReq sockId) (HttpPhase.close e stepCount accRev)
      | _ =>
        sendNetHttp ctx (NetCap.closeReq sockId) (HttpPhase.close IxOS.Net.errInval stepCount accRev)
    | HttpPhase.close errCode stepCount rawRespRev =>
      handleCompletedHttp ctx errCode stepCount rawRespRev
    | _ =>
      sayPrompt ctx "[error] internal HTTP state error\n"
  | Step2.go _ s => forceStep (handleHttpNetRespGo s ctx hp resp)

private def handleHttpNetResp (ctx : AgentCtx) (hp : HttpPhase) (resp : NetResp) :
    AgentStep AgentState :=
  handleHttpNetRespGo Step2.stop ctx hp resp

/-- Parse and dispatch one interactive console command or user coding task prompt. -/
private def dispatchLineGo (f : Step2) (ctx : AgentCtx) (rawLine : List UInt8) :
    AgentStep AgentState :=
  match f with
  | Step2.stop =>
    let trimmed := trimAsciiBytes rawLine
    match trimmed with
    | [] => AgentStep.consoleWrite "ix-agent> " (AgentState.promptWait ctx)
    | _ :: _ =>
      let (cmdBs, restBs) := splitFirstWord trimmed
      let cmd := bytesToString cmdBs
      let arg := bytesToString restBs
      if strEq cmd "/quit" || strEq cmd "quit" || strEq cmd "/exit" then
        sayThen ctx "IxAgent shutting down cleanly.\n" WriteNext.shutdownFs
      else if strEq cmd "/help" then
        sayPrompt ctx
          ("Commands: /help | /caps | /port <1..65535> | /model <name> | " ++
           "/path </v1/...> | /key <token> | /reset | /quit\n" ++
           "Anything else is sent as a coding task to the LLM gateway.\n")
      else if strEq cmd "/caps" then
        let netLine :=
          if ctx.hasNet then
            strCat ["  NetCap = chans=(", decStr ctx.netReqCid, ",", decStr ctx.netRespCid,
                    ") endpoint=127.0.0.1:", decStr ctx.llmPort, ctx.llmPath, "\n"]
          else
            "  NetCap = none\n"
        sayPrompt ctx
          (strCat [
            "IxAgent capabilities (zero ambient authority):\n",
            "  DirCap = chans=(", decStr ctx.fsReqCid, ",", decStr ctx.fsRespCid, ")\n",
            netLine,
            "  model  = ", ctx.llmModel, " | history=", decStr (listLenU64 ctx.history), " msgs\n"
          ])
      else if strEq cmd "/port" then
        match parseU64Bytes restBs with
        | some p =>
          if !u64Eq p 0 && u64Lt p 65536 then
            let ctx' := { ctx with llmPort := p }
            sayPrompt ctx' (strCat ["LLM gateway port set to ", decStr p, "\n"])
          else
            sayPrompt ctx "[error] /port requires an integer in 1..65535\n"
        | none =>
          sayPrompt ctx "[error] /port requires an integer in 1..65535\n"
      else if strEq cmd "/model" then
        match restBs with
        | [] => sayPrompt ctx "[error] /model requires a non-empty model name\n"
        | _ :: _ =>
          if hasCrLfBytes restBs || hasNulBytes restBs then
            sayPrompt ctx "[error] /model rejects CR/LF/NUL characters\n"
          else
            let ctx' := { ctx with llmModel := arg }
            sayPrompt ctx' (strCat ["LLM model set to ", arg, "\n"])
      else if strEq cmd "/path" then
        match restBs with
        | p0 :: _ =>
          if !u8Eq p0 47 || hasCrLfBytes restBs || hasNulBytes restBs then
            sayPrompt ctx "[error] /path must start with '/' and contain no CR/LF/NUL\n"
          else
            let ctx' := { ctx with llmPath := arg }
            sayPrompt ctx' (strCat ["LLM API path set to ", arg, "\n"])
        | [] =>
          sayPrompt ctx "[error] /path must start with '/'\n"
      else if strEq cmd "/key" then
        if hasCrLfBytes restBs || hasNulBytes restBs then
          sayPrompt ctx "[error] /key rejects CR/LF/NUL characters\n"
        else
          let ctx' := { ctx with apiKey := arg }
          sayPrompt ctx' "LLM API key updated.\n"
      else if strEq cmd "/reset" then
        let ctx' := { ctx with history := [AgentMsg.system agentSystemPrompt] }
        sayPrompt ctx' "Conversation history reset.\n"
      else
        let promptText := bytesToString trimmed
        let ctx' := { ctx with history := listApp ctx.history [AgentMsg.user promptText] }
        startLlmRequest ctx' 0
  | Step2.go _ s => forceStep (dispatchLineGo s ctx rawLine)

private def dispatchLine (ctx : AgentCtx) (rawLine : List UInt8) : AgentStep AgentState :=
  dispatchLineGo Step2.stop ctx rawLine

/-- Boot channel discovery transition (`getBootInfo` -> `getExtChans`). -/
private def stepBootGo (f : Step2) (bp : BootPhase) (ev : AgentEvent) : AgentStep AgentState :=
  match f with
  | Step2.stop =>
    match bp with
    | BootPhase.waitInfo =>
      match ev with
      | AgentEvent.okWord w =>
        let fsReq  := (w >>> 32) &&& 0xFFFF
        let fsResp := (w >>> 16) &&& 0xFFFF
        let acc    := w &&& 0xFFFF
        AgentStep.getExtChans (AgentState.boot (BootPhase.waitExt fsReq fsResp acc))
      | _ => AgentStep.exit 1
    | BootPhase.waitExt fsReq fsResp acc =>
      let (netReq, netResp, hasNet) : UInt64 × UInt64 × Bool :=
        match ev with
        | AgentEvent.okWord ew =>
          let ch2  := (ew >>> 32) &&& 0xFFFF
          let ch3  := (ew >>> 16) &&& 0xFFFF
          let mask := ew &&& 0xFFFF
          (ch2, ch3, u64Eq (mask &&& 12) 12)
        | _ => (0, 0, false)
      let ctx : AgentCtx :=
        { fsReqCid   := fsReq
          fsRespCid  := fsResp
          netReqCid  := netReq
          netRespCid := netResp
          hasNet     := hasNet
          account    := acc
          llmPort    := defaultLlmPort
          llmModel   := defaultModel
          llmPath    := defaultApiPath
          apiKey     := ""
          history    := [AgentMsg.system agentSystemPrompt] }
      let banner :=
        if hasNet then
          "IxAgent (100% Pure Ix, capability-confined) ready [DirCap+NetCap]\n"
        else
          "IxAgent (100% Pure Ix, capability-confined) ready [DirCap only]\n"
      sayPrompt ctx banner
  | Step2.go _ s => forceStep (stepBootGo s bp ev)

private def stepBoot (bp : BootPhase) (ev : AgentEvent) : AgentStep AgentState :=
  stepBootGo Step2.stop bp ev

/-- Advance `WriteNext` continuations after a `consoleWrite` completes. -/
private def stepWriteNextGo (f : Step2) (ctx : AgentCtx) (next : WriteNext) :
    AgentStep AgentState :=
  match f with
  | Step2.stop =>
    match next with
    | WriteNext.toPrompt =>
      AgentStep.consoleWrite "ix-agent> " (AgentState.promptWait ctx)
    | WriteNext.startLlm stepCount =>
      startLlmRequest ctx stepCount
    | WriteNext.nextTool pending stepCount =>
      match pending with
      | [] => startLlmRequest ctx stepCount
      | tc :: rest => dispatchTool ctx tc rest stepCount
    | WriteNext.shutdownFs =>
      AgentStep.sendFrozen 0 DirCap.quitReq (AgentState.shutdownFsRpc ctx false)
    | WriteNext.shutdownNet =>
      if ctx.hasNet then
        AgentStep.sendChan ctx.netReqCid netReqHash NetCap.quitReq
          (AgentState.shutdownNetRpc ctx false)
      else
        AgentStep.exit 0
    | WriteNext.exitZero =>
      AgentStep.exit 0
  | Step2.go _ s => forceStep (stepWriteNextGo s ctx next)

private def stepWriteNext (ctx : AgentCtx) (next : WriteNext) : AgentStep AgentState :=
  stepWriteNextGo Step2.stop ctx next

/-- Resume a yielded HTTP retry (`connectYield` / `sendYield` / `recvYield`). -/
private def stepHttpYieldGo (f : Step2) (ctx : AgentCtx) (hp : HttpPhase) :
    AgentStep AgentState :=
  match f with
  | Step2.stop =>
    match hp with
    | HttpPhase.connectYield reqBytes retries stepCount =>
      sendNetHttp ctx (NetCap.tcpConnectReq ipv4Loopback ctx.llmPort)
        (HttpPhase.connect reqBytes retries stepCount)
    | HttpPhase.sendYield sockId cur rem retries stepCount =>
      sendNetHttp ctx (NetCap.sendReq sockId cur)
        (HttpPhase.send sockId cur rem retries stepCount)
    | HttpPhase.recvYield sockId totalBytes retries stepCount accRev =>
      sendNetHttp ctx (NetCap.recvReq sockId maxNetChunkBytes)
        (HttpPhase.recv sockId totalBytes retries stepCount accRev)
    | _ =>
      sayPrompt ctx "[error] internal HTTP yield error\n"
  | Step2.go _ s => forceStep (stepHttpYieldGo s ctx hp)

private def stepHttpYield (ctx : AgentCtx) (hp : HttpPhase) : AgentStep AgentState :=
  stepHttpYieldGo Step2.stop ctx hp

/-- 100% Pure-Ix Capability-Confined AI Coding Agent SIP actor entrypoint (`runAgentActor`). -/
def runAgentActor (st : AgentState) (ev : AgentEvent) : AgentStep AgentState :=
  match st with
  | AgentState.bootInit =>
    AgentStep.getBootInfo (AgentState.boot BootPhase.waitInfo)
  | AgentState.boot bp =>
    stepBoot bp ev
  | AgentState.prompt ctx =>
    AgentStep.consoleWrite "ix-agent> " (AgentState.promptWait ctx)
  | AgentState.promptWait ctx =>
    AgentStep.consoleReadLine (AgentState.waitLine ctx)
  | AgentState.waitLine ctx =>
    match ev with
    | AgentEvent.okBytes bs _ => dispatchLine ctx bs.data.toList
    | _ => sayThen ctx "\nIxAgent shutting down cleanly.\n" WriteNext.shutdownFs
  | AgentState.writeThen ctx next =>
    stepWriteNext ctx next
  | AgentState.netRpc ctx sent hp =>
    if !sent then
      match ev with
      | AgentEvent.okWord _ =>
        AgentStep.recvChan ctx.netRespCid netRespHash 8 (AgentState.netRpc ctx true hp)
      | _ =>
        sayPrompt ctx "[error] NetCap send IPC failed\n"
    else
      match ev with
      | AgentEvent.okNetResp resp _ => handleHttpNetResp ctx hp resp
      | _ => sayPrompt ctx "[error] NetCap recv IPC failed\n"
  | AgentState.httpYield ctx hp =>
    stepHttpYield ctx hp
  | AgentState.toolFsRpc ctx sent tc rest stepCount tfp =>
    if !sent then
      match ev with
      | AgentEvent.okWord _ =>
        AgentStep.recvChan ctx.fsRespCid fsRespHash 4
          (AgentState.toolFsRpc ctx true tc rest stepCount tfp)
      | _ =>
        finishToolResult ctx tc rest stepCount "fs error: DirCap send IPC failed"
    else
      match ev with
      | AgentEvent.okReply resp _ => handleToolFsResp ctx tc rest stepCount tfp resp
      | _ => finishToolResult ctx tc rest stepCount "fs error: DirCap recv IPC failed"
  | AgentState.shutdownFsRpc ctx sent =>
    if !sent then
      match ev with
      | AgentEvent.okWord _ =>
        AgentStep.recvChan ctx.fsRespCid fsRespHash 4 (AgentState.shutdownFsRpc ctx true)
      | _ =>
        stepWriteNext ctx WriteNext.shutdownNet
    else
      stepWriteNext ctx WriteNext.shutdownNet
  | AgentState.shutdownNetRpc ctx sent =>
    if !sent then
      match ev with
      | AgentEvent.okWord _ =>
        AgentStep.recvChan ctx.netRespCid netRespHash 8 (AgentState.shutdownNetRpc ctx true)
      | _ =>
        AgentStep.exit 0
    else
      AgentStep.exit 0

/-! ## 5. Machine-Checked Soundness Theorems (Standard Lean Axioms Only) -/

/-- Universal byte-conservation theorem for `takeChunkGo`: chunking never drops, duplicates,
or reorders any byte (`accRev.reverse ++ xs = chunk ++ rest`). -/
theorem takeChunkGo_append (rem : UInt64) (accRev xs : List UInt8) :
    let (chunk, rest) := takeChunkGo rem accRev xs
    accRev.reverse ++ xs = chunk ++ rest := by
  induction xs generalizing rem accRev with
  | nil =>
    simp [takeChunkGo, revAcc_eq]
  | cons b bs ih =>
    dsimp only [takeChunkGo]
    split
    · simp [revAcc_eq]
    · have h := ih (rem - 1) (b :: accRev)
      simpa [List.reverse_cons, List.append_assoc] using h

/-- Universal byte-conservation theorem for `takeChunk`: for every byte list `xs` and chunk
limit `maxLen`, concatenating the returned `(chunk, rest)` equals `xs`. -/
theorem takeChunk_append (maxLen : UInt64) (xs : List UInt8) :
    let (chunk, rest) := takeChunk maxLen xs
    chunk ++ rest = xs := by
  have h := takeChunkGo_append maxLen [] xs
  simpa [takeChunk] using h.symm

/-- Predicate asserting an `AgentStep` does NOT emit any `FsReq` (`sendFrozen` / `sendOwned`). -/
def isNoFsSend {S : Type} : AgentStep S → Prop
  | AgentStep.sendFrozen _ _ _ => False
  | AgentStep.sendOwned _ _ _  => False
  | _                          => True

/-- Booting `runAgentActor` from initial state `bootInit` queries `getBootInfo`. -/
theorem runAgentActor_boot_queries_info :
    runAgentActor AgentState.bootInit AgentEvent.init =
      AgentStep.getBootInfo (AgentState.boot BootPhase.waitInfo) := rfl

/-- Booting with `ch0..ch3` bound (`chSetMask = 15`) binds `(netReq, netResp)` and enables
`NetCap`. -/
theorem runAgentActor_boot_discovers_net (fsReq fsResp acc : UInt64) :
    runAgentActor (AgentState.boot (BootPhase.waitExt fsReq fsResp acc))
      (AgentEvent.okWord (((2 : UInt64) <<< 32) ||| ((3 : UInt64) <<< 16) ||| 15)) =
    AgentStep.consoleWrite
      "IxAgent (100% Pure Ix, capability-confined) ready [DirCap+NetCap]\n"
      (AgentState.writeThen
        { fsReqCid := fsReq, fsRespCid := fsResp, netReqCid := 2, netRespCid := 3,
          hasNet := true, account := acc, llmPort := defaultLlmPort,
          llmModel := defaultModel, llmPath := defaultApiPath, apiKey := "",
          history := [AgentMsg.system agentSystemPrompt] }
        WriteNext.toPrompt) := rfl

/-- Booting with only `ch0..ch1` bound (`chSetMask = 3`) sets `hasNet = false`. -/
theorem runAgentActor_boot_discovers_no_net (fsReq fsResp acc : UInt64) :
    runAgentActor (AgentState.boot (BootPhase.waitExt fsReq fsResp acc))
      (AgentEvent.okWord 3) =
    AgentStep.consoleWrite
      "IxAgent (100% Pure Ix, capability-confined) ready [DirCap only]\n"
      (AgentState.writeThen
        { fsReqCid := fsReq, fsRespCid := fsResp, netReqCid := 0, netRespCid := 0,
          hasNet := false, account := acc, llmPort := defaultLlmPort,
          llmModel := defaultModel, llmPath := defaultApiPath, apiKey := "",
          history := [AgentMsg.system agentSystemPrompt] }
        WriteNext.toPrompt) := rfl

/-- Fail-closed traversal guard: `read_file` with `"../../etc/passwd"` is rejected BEFORE any
`FsReq` is sent to `DirCap`. -/
theorem dispatchTool_rejects_traversal_read (ctx : AgentCtx) (rest : List AgentToolCall)
    (stepCount : UInt64) :
    let tc : AgentToolCall :=
      { callId := "c1", name := "read_file",
        argsVal := .jObj [("path", .jStr "../../etc/passwd")],
        argsRaw := "{\"path\":\"../../etc/passwd\"}" }
    isNoFsSend (dispatchTool ctx tc rest stepCount) := by
  have hBad : isSafeRelPath "../../etc/passwd" = false := by decide
  have hName1 : strEq "read_file" "list_dir" = false := by decide
  have hName2 : strEq "read_file" "stat_path" = false := by decide
  have hName3 : strEq "read_file" "read_file" = true := by decide
  have hGet : (JsonVal.jObj [("path", .jStr "../../etc/passwd")]).getStr "path" =
      some "../../etc/passwd" := by decide
  simp only [dispatchTool, dispatchToolGo, hName1, hName2, hName3, hGet, hBad, ↓reduceIte,
    Bool.not_false, finishToolResult, finishToolResultGo, sayThen, sayThenGo]
  cases rest <;> trivial

/-- Fail-closed traversal guard: `write_file` with `"/etc/shadow"` is rejected BEFORE any
`FsReq` is sent to `DirCap`. -/
theorem dispatchTool_rejects_traversal_write (ctx : AgentCtx) (rest : List AgentToolCall)
    (stepCount : UInt64) :
    let tc : AgentToolCall :=
      { callId := "c2", name := "write_file",
        argsVal := .jObj [("path", .jStr "/etc/shadow"), ("content", .jStr "x")],
        argsRaw := "{\"path\":\"/etc/shadow\",\"content\":\"x\"}" }
    isNoFsSend (dispatchTool ctx tc rest stepCount) := by
  have hBad : isSafeRelPath "/etc/shadow" = false := by decide
  have h1 : strEq "write_file" "list_dir" = false := by decide
  have h2 : strEq "write_file" "stat_path" = false := by decide
  have h3 : strEq "write_file" "read_file" = false := by decide
  have h4 : strEq "write_file" "write_file" = true := by decide
  have hP : (JsonVal.jObj [("path", .jStr "/etc/shadow"), ("content", .jStr "x")]).getStr "path" =
      some "/etc/shadow" := by decide
  have hC : (JsonVal.jObj [("path", .jStr "/etc/shadow"), ("content", .jStr "x")]).getStr "content" =
      some "x" := by decide
  simp only [dispatchTool, dispatchToolGo, h1, h2, h3, h4, hP, hC, hBad, ↓reduceIte,
    Bool.not_false, finishToolResult, finishToolResultGo, sayThen, sayThenGo]
  cases rest <;> trivial

/-- Fail-closed traversal guard: `list_dir` with `".."` is rejected BEFORE any `FsReq` is sent
to `DirCap`. -/
theorem dispatchTool_rejects_traversal_list (ctx : AgentCtx) (rest : List AgentToolCall)
    (stepCount : UInt64) :
    let tc : AgentToolCall :=
      { callId := "c3", name := "list_dir",
        argsVal := .jObj [("path", .jStr "..")],
        argsRaw := "{\"path\":\"..\"}" }
    isNoFsSend (dispatchTool ctx tc rest stepCount) := by
  have hBad : isSafeDirPath ".." = false := by decide
  have h1 : strEq "list_dir" "list_dir" = true := by decide
  have hP : (JsonVal.jObj [("path", .jStr "..")]).getStr "path" = some ".." := by decide
  have hB : bytesOfStr ".." = [46, 46] := by decide
  simp only [dispatchTool, dispatchToolGo, h1, hP, hB, hBad, ↓reduceIte, Bool.not_false,
    finishToolResult, finishToolResultGo, sayThen, sayThenGo]
  cases rest <;> trivial

/-- Fail-closed tool whitelist: an unknown tool name NEVER emits any `FsReq`. -/
theorem dispatchTool_rejects_unknown_tool (ctx : AgentCtx) (rest : List AgentToolCall)
    (stepCount : UInt64) :
    let tc : AgentToolCall :=
      { callId := "c4", name := "exec_shell",
        argsVal := .jObj [("cmd", .jStr "rm -rf /")],
        argsRaw := "{\"cmd\":\"rm -rf /\"}" }
    isNoFsSend (dispatchTool ctx tc rest stepCount) := by
  have h1 : strEq "exec_shell" "list_dir" = false := by decide
  have h2 : strEq "exec_shell" "stat_path" = false := by decide
  have h3 : strEq "exec_shell" "read_file" = false := by decide
  have h4 : strEq "exec_shell" "write_file" = false := by decide
  have h5 : strEq "exec_shell" "edit_file" = false := by decide
  have h6 : strEq "exec_shell" "delete_file" = false := by decide
  have h7 : strEq "exec_shell" "search_file" = false := by decide
  simp only [dispatchTool, dispatchToolGo, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte,
    Bool.false_eq_true, finishToolResult, finishToolResultGo, sayThen, sayThenGo]
  cases rest <;> trivial

/-- Fail-closed surgical edit guard: when `applyEdit` rejects an ambiguous target
(`replaceAll = false`), `finishReadTool` NEVER emits an `FsReq.write` to `DirCap`. -/
theorem finishReadTool_ambiguous_edit_no_write (ctx : AgentCtx) (tc : AgentToolCall)
    (rest : List AgentToolCall) (stepCount : UInt64) :
    isNoFsSend (finishReadTool ctx tc rest stepCount
      (bytesOfStr "foo\nfoo\n") (ReadPurpose.toolEdit "app.txt" "foo" "bar" false)) := by
  have hText : bytesToString (bytesOfStr "foo\nfoo\n") = "foo\nfoo\n" := rfl
  have hErr : applyEdit "foo\nfoo\n" "foo" "bar" false = .error (.ambiguous 2) := rfl
  simp only [finishReadTool, finishReadToolGo, hText, hErr, finishToolResult, finishToolResultGo,
    sayThen, sayThenGo]
  cases rest <;> trivial

end IxOS.Agent

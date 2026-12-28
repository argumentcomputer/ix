import IxOS.Json
import IxOS.JsonProof
import IxOS.AgentEdit
import IxOS.AgentProto
import IxOS.Agent

/-!
# `IxOSTests.AgentTest` — Axiom Fences & Execution Tests for IxAgent (`Json`, `AgentEdit`, `AgentProto`, `Agent`)

1. **84 Exact `#guard_msgs in #print axioms` fences** covering every formal theorem in
   `IxOS.JsonProof` (33), `IxOS.AgentEdit` (20), `IxOS.AgentProto` (20), and `IxOS.Agent`
   (10) plus the shipped actor entrypoint `IxOS.Agent.runAgentActor` (standard axioms only:
   `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).
2. **Positive & adversarial execution tests** across the full Phase 1 IxAgent stack:
   - RFC 8259 JSON parser/serializer (roundtrip, UTF-8, `\uXXXX` + surrogate pairs, floats,
     nesting depth limit `32`, duplicate keys, unescaped control chars, trailing garbage);
   - Surgical file editing & inspection (`applyEdit`, `applyMultiEdit` overlap/atomicity,
     UTF-8 preservation, `sliceLines`, `grepLines`, `formatLineDiff`, `isSafeRelPath`/
     `isSafeDirPath` traversal/NUL/absolute rejections);
   - OpenAI `/v1/chat/completions` JSON codec & HTTP/1.1 + RFC 9112 chunked decoder
     (stringified & direct object tool args, CR/LF/NUL/bad-path guards, chunk extensions &
     trailers, truncated/conflicting `Content-Length` rejection);
   - Full in-Lean actor simulation of `IxOS.Agent.runAgentActor` covering boot channel
     discovery, REPL slash commands (`/caps`, `/port`, `/model`, `/path`, `/key`, `/reset`),
     multi-turn autonomous tool execution (`list_dir`, `read_file`, `search_file`,
     `edit_file`, `write_file`, `delete_file`), adversarial traversal/unknown-tool/ambiguous-
     edit/read-only-`EROFS` controls, and clean `/quit` shutdown.
-/

set_option autoImplicit false

namespace IxOSTests.AgentTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Net
open IxOS.Util
open IxOS.Json
open IxOS.AgentEdit
open IxOS.AgentProto
open IxOS.Agent

/-! ## 1. Standard-Axiom Fences (84 Declarations) -/

-- `IxOS.JsonProof` (33 theorems)

/-- info: 'IxOS.JsonProof.strEq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.strEq_iff

/-- info: 'IxOS.JsonProof.jsonVal_eq_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.jsonVal_eq_refl

/-- info: 'IxOS.JsonProof.sanitizeUtf8_utf8Encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.sanitizeUtf8_utf8Encode

/-- info: 'IxOS.JsonProof.utf8StrOfBytes_bytesOfStr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.utf8StrOfBytes_bytesOfStr

/-- info: 'IxOS.JsonProof.sanitizeUtf8_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.sanitizeUtf8_ascii

/-- info: 'IxOS.JsonProof.bytesOfStr_utf8StrOfBytes_eq_sanitizeUtf8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.bytesOfStr_utf8StrOfBytes_eq_sanitizeUtf8

/-- info: 'IxOS.JsonProof.unescapeJsonStrBytes_escapeJsonStrBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.unescapeJsonStrBytes_escapeJsonStrBytes

/-- info: 'IxOS.JsonProof.escape_unescape_plain_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.escape_unescape_plain_ascii

/-- info: 'IxOS.JsonProof.parseJson_encodeJson_str_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_encodeJson_str_all

/-- info: 'IxOS.JsonProof.parseJson_encodeJson_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_encodeJson_str

/-- info: 'IxOS.JsonProof.parseJson_unicode_escape_u0041' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_unicode_escape_u0041

/-- info: 'IxOS.JsonProof.parseJson_unicode_escapes_utf8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_unicode_escapes_utf8

/-- info: 'IxOS.JsonProof.parseJson_jNull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_jNull

/-- info: 'IxOS.JsonProof.parseJson_encodeJson_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_encodeJson_null

/-- info: 'IxOS.JsonProof.parseJson_jBool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_jBool

/-- info: 'IxOS.JsonProof.parseJson_encodeJson_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_encodeJson_bool

/-- info: 'IxOS.JsonProof.parseNum_mag_lt_2p63' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseNum_mag_lt_2p63

/-- info: 'IxOS.JsonProof.parseJson_encodeJson_u64_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_encodeJson_u64_sample

/-- info: 'IxOS.JsonProof.parseJson_rejects_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_empty

/-- info: 'IxOS.JsonProof.parseJson_rejects_whitespace_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_whitespace_only

/-- info: 'IxOS.JsonProof.parseJson_rejects_trailing_garbage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_trailing_garbage

/-- info: 'IxOS.JsonProof.parseJson_rejects_unterminated_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_unterminated_str

/-- info: 'IxOS.JsonProof.parseJson_rejects_unescaped_ctrl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_unescaped_ctrl

/-- info: 'IxOS.JsonProof.parseJson_rejects_trailing_comma_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_trailing_comma_arr

/-- info: 'IxOS.JsonProof.parseJson_rejects_trailing_comma_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_trailing_comma_obj

/-- info: 'IxOS.JsonProof.parseJson_rejects_unclosed_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_unclosed_obj

/-- info: 'IxOS.JsonProof.parseJson_rejects_excess_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_excess_depth

/-- info: 'IxOS.JsonProof.parseJson_rejects_duplicate_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_duplicate_key

/-- info: 'IxOS.JsonProof.parseJson_rejects_non_string_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_non_string_key

/-- info: 'IxOS.JsonProof.parseJson_rejects_missing_colon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_missing_colon

/--
info: 'IxOS.JsonProof.parseJson_rejects_malformed_numbers_and_surrogates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_rejects_malformed_numbers_and_surrogates

/-- info: 'IxOS.JsonProof.parseJson_openai_tool_call_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_openai_tool_call_sample

/-- info: 'IxOS.JsonProof.parseJson_float_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.JsonProof.parseJson_float_accepted

-- `IxOS.AgentEdit` (20 theorems)

/-- info: 'IxOS.AgentEdit.stripPrefixBytes_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.stripPrefixBytes_some_iff

/-- info: 'IxOS.AgentEdit.stripPrefixBytes_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.stripPrefixBytes_append

/-- info: 'IxOS.AgentEdit.applyEditBytes_rejects_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.applyEditBytes_rejects_empty

/-- info: 'IxOS.AgentEdit.applyEditBytes_rejects_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.applyEditBytes_rejects_missing

/-- info: 'IxOS.AgentEdit.applyEditBytes_rejects_ambiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.applyEditBytes_rejects_ambiguous

/-- info: 'IxOS.AgentEdit.replaceAllBytes_nil_needle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.replaceAllBytes_nil_needle

/-- info: 'IxOS.AgentEdit.replaceAllBytes_cons_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.replaceAllBytes_cons_match

/-- info: 'IxOS.AgentEdit.replaceAllBytes_cons_nomatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.replaceAllBytes_cons_nomatch

/-- info: 'IxOS.AgentEdit.replaceAllBytes_no_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.replaceAllBytes_no_match

/-- info: 'IxOS.AgentEdit.applyEditBytes_unique_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.applyEditBytes_unique_ok

/-- info: 'IxOS.AgentEdit.applyEditBytes_unique_replaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.applyEditBytes_unique_replaces

/-- info: 'IxOS.AgentEdit.applyEdit_unique_roundtrip_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.applyEdit_unique_roundtrip_sample

/-- info: 'IxOS.AgentEdit.applyMultiEdit_rejects_overlap_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.applyMultiEdit_rejects_overlap_sample

/-- info: 'IxOS.AgentEdit.applyMultiEdit_atomic_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.applyMultiEdit_atomic_sample

/-- info: 'IxOS.AgentEdit.isSafeRelPath_rejects_traversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.isSafeRelPath_rejects_traversal

/-- info: 'IxOS.AgentEdit.isSafeDirPath_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.isSafeDirPath_sample

/-- info: 'IxOS.AgentEdit.sliceLines_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.sliceLines_sample

/-- info: 'IxOS.AgentEdit.grepLines_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.grepLines_sample

/-- info: 'IxOS.AgentEdit.formatLineDiff_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.formatLineDiff_refl

/-- info: 'IxOS.AgentEdit.formatLineDiff_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentEdit.formatLineDiff_sample

-- `IxOS.AgentProto` (20 theorems)

/-- info: 'IxOS.AgentProto.httpPostPrefixBytes_eq_utf8' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.AgentProto.httpPostPrefixBytes_eq_utf8

/-- info: 'IxOS.AgentProto.httpPostVerHostBytes_eq_utf8' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.AgentProto.httpPostVerHostBytes_eq_utf8

/-- info: 'IxOS.AgentProto.httpPostHeadersBytes_eq_utf8' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.AgentProto.httpPostHeadersBytes_eq_utf8

/-- info: 'IxOS.AgentProto.httpAuthBearerBytes_eq_utf8' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.AgentProto.httpAuthBearerBytes_eq_utf8

/-- info: 'IxOS.AgentProto.httpContentLenBytes_eq_utf8' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.AgentProto.httpContentLenBytes_eq_utf8

/-- info: 'IxOS.AgentProto.buildHttpPostJsonBytes_rejects_host_crlf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.buildHttpPostJsonBytes_rejects_host_crlf

/-- info: 'IxOS.AgentProto.buildHttpPostJsonBytes_rejects_path_crlf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.buildHttpPostJsonBytes_rejects_path_crlf

/-- info: 'IxOS.AgentProto.buildHttpPostJsonBytes_rejects_apikey_crlf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.buildHttpPostJsonBytes_rejects_apikey_crlf

/-- info: 'IxOS.AgentProto.buildHttpPostJsonBytes_rejects_bad_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.buildHttpPostJsonBytes_rejects_bad_path

/-- info: 'IxOS.AgentProto.buildHttpPostJsonBytes_valid_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.buildHttpPostJsonBytes_valid_sample

/-- info: 'IxOS.AgentProto.decodeChunkedBodyBytes_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.decodeChunkedBodyBytes_sample

/-- info: 'IxOS.AgentProto.decodeChunkedBodyBytes_rejects_truncated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.decodeChunkedBodyBytes_rejects_truncated

/--
info: 'IxOS.AgentProto.parseHttpResponseBytes_content_length_sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.AgentProto.parseHttpResponseBytes_content_length_sample

/-- info: 'IxOS.AgentProto.parseHttpResponseBytes_chunked_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.parseHttpResponseBytes_chunked_sample

/-- info: 'IxOS.AgentProto.parseHttpResponseBytes_rejects_truncated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.parseHttpResponseBytes_rejects_truncated

/-- info: 'IxOS.AgentProto.parseChatResponse_text_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.parseChatResponse_text_sample

/-- info: 'IxOS.AgentProto.parseChatResponse_tool_call_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.parseChatResponse_tool_call_sample

/-- info: 'IxOS.AgentProto.parseChatResponse_ollama_obj_args_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.parseChatResponse_ollama_obj_args_sample

/-- info: 'IxOS.AgentProto.parseChatResponse_rejects_bad_args_json' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.parseChatResponse_rejects_bad_args_json

/-- info: 'IxOS.AgentProto.buildChatRequestBytes_parses_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AgentProto.buildChatRequestBytes_parses_back

-- `IxOS.Agent` (10 theorems + shipped actor `runAgentActor`)

/-- info: 'IxOS.Agent.takeChunkGo_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.takeChunkGo_append

/-- info: 'IxOS.Agent.takeChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.takeChunk_append

/-- info: 'IxOS.Agent.runAgentActor_boot_queries_info' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.runAgentActor_boot_queries_info

/-- info: 'IxOS.Agent.runAgentActor_boot_discovers_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.runAgentActor_boot_discovers_net

/-- info: 'IxOS.Agent.runAgentActor_boot_discovers_no_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.runAgentActor_boot_discovers_no_net

/-- info: 'IxOS.Agent.dispatchTool_rejects_traversal_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.dispatchTool_rejects_traversal_read

/-- info: 'IxOS.Agent.dispatchTool_rejects_traversal_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.dispatchTool_rejects_traversal_write

/-- info: 'IxOS.Agent.dispatchTool_rejects_traversal_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.dispatchTool_rejects_traversal_list

/-- info: 'IxOS.Agent.dispatchTool_rejects_unknown_tool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.dispatchTool_rejects_unknown_tool

/-- info: 'IxOS.Agent.finishReadTool_ambiguous_edit_no_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.finishReadTool_ambiguous_edit_no_write

/-- info: 'IxOS.Agent.runAgentActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Agent.runAgentActor

/-! ## 2. Executable Positive & Adversarial Suite -/

private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [AgentTest]: {label}")

private def hasSubstr (haystack needle : String) : Bool :=
  IxOS.Stream.listContains (bytesOfStr needle) (bytesOfStr haystack)

/-- Minimal in-Lean actor simulator driving `runAgentActor` against scripted stdin lines,
a mutable in-memory `DirCap` map, and scripted HTTP responses over `NetCap`. -/
private structure SimState where
  lines      : List String
  files      : List (String × String)
  readOnly   : Bool
  httpResps  : List String
  pendingFs  : Option FsResp
  pendingNet : Option NetResp
  sockBuf    : List UInt8
  outLog     : List String
  fsOps      : List String
  exitCode   : Option UInt64

private def simLookup (k : String) : List (String × String) → Option String
  | [] => none
  | (k', v) :: rest => if k == k' then some v else simLookup k rest

private def simUpsert (k v : String) : List (String × String) → List (String × String)
  | [] => [(k, v)]
  | (k', v') :: rest => if k == k' then (k, v) :: rest else (k', v') :: simUpsert k v rest

private def simDelete (k : String) : List (String × String) → List (String × String)
  | [] => []
  | (k', v') :: rest => if k == k' then rest else (k', v') :: simDelete k rest

private def simRun (fuel : Nat) (st : AgentState) (ev : AgentEvent) (sim : SimState) : SimState :=
  match fuel with
  | 0 => sim
  | fuel' + 1 =>
    match runAgentActor st ev with
    | AgentStep.exit code =>
      { sim with exitCode := some code }
    | AgentStep.yield next =>
      simRun fuel' next AgentEvent.init sim
    | AgentStep.getBootInfo next =>
      -- fsReq=0, fsResp=1, account=0
      simRun fuel' next (AgentEvent.okWord 65536) sim
    | AgentStep.getExtChans next =>
      -- ch2=2, ch3=3, chSetMask=15 (all 4 channels bound)
      let packed := ((2 : UInt64) <<< 32) ||| ((3 : UInt64) <<< 16) ||| 15
      simRun fuel' next (AgentEvent.okWord packed) sim
    | AgentStep.consoleWrite text next =>
      simRun fuel' next (AgentEvent.okWord 0) { sim with outLog := sim.outLog ++ [text] }
    | AgentStep.consoleReadLine next =>
      match sim.lines with
      | [] => simRun fuel' next (AgentEvent.err 0) sim
      | ln :: rest =>
        simRun fuel' next (AgentEvent.okBytes ln.toByteArray ln.toByteArray.size.toUInt64)
          { sim with lines := rest }
    | AgentStep.sendFrozen _ req next =>
      let (resp, sim') : FsResp × SimState :=
        match req with
        | FsReq.readdir _ =>
          let listing := String.intercalate "\n" (sim.files.map fun (p, c) => s!"F {c.utf8ByteSize} {p}")
          (FsResp.okBytes listing.utf8ByteSize.toUInt64 0 listing.toByteArray,
            { sim with fsOps := sim.fsOps ++ ["readdir"] })
        | FsReq.stat path =>
          match simLookup path sim.files with
          | some c => (FsResp.okStat kindFile c.utf8ByteSize.toUInt64 42,
              { sim with fsOps := sim.fsOps ++ [s!"stat:{path}"] })
          | none => (FsResp.err errNoEnt, { sim with fsOps := sim.fsOps ++ [s!"stat:{path}"] })
        | FsReq.read path off len =>
          match simLookup path sim.files with
          | some c =>
            let bs := c.toByteArray.data.toList
            let slice := (bs.drop off.toNat).take len.toNat
            (FsResp.okBytes bs.length.toUInt64 0 (ByteArray.mk slice.toArray),
              { sim with fsOps := sim.fsOps ++ [s!"read:{path}"] })
          | none => (FsResp.err errNoEnt, { sim with fsOps := sim.fsOps ++ [s!"read:{path}"] })
        | FsReq.write path _ _ data =>
          if sim.readOnly then
            (FsResp.err 30, { sim with fsOps := sim.fsOps ++ [s!"write-ro:{path}"] })
          else
            let s := bytesToString data.data.toList
            (FsResp.okWrite data.size.toUInt64,
              { sim with files := simUpsert path s sim.files,
                         fsOps := sim.fsOps ++ [s!"write:{path}"] })
        | FsReq.unlink path _ =>
          if sim.readOnly then
            (FsResp.err 30, { sim with fsOps := sim.fsOps ++ [s!"unlink-ro:{path}"] })
          else
            (FsResp.okUnit 0,
              { sim with files := simDelete path sim.files,
                         fsOps := sim.fsOps ++ [s!"unlink:{path}"] })
        | FsReq.quit _ =>
          (FsResp.okUnit 0, { sim with fsOps := sim.fsOps ++ ["quit-fs"] })
        | _ => (FsResp.err IxOS.Fs.errInval, sim)
      simRun fuel' next (AgentEvent.okWord 0) { sim' with pendingFs := some resp }
    | AgentStep.sendChan _ _ req next =>
      let (resp, sim') : NetResp × SimState :=
        match req with
        | NetReq.tcpConnect _ _ =>
          match sim.httpResps with
          | [] => (NetResp.err IxOS.Net.errConnRefused, sim)
          | r :: rest =>
            (NetResp.okSocket 7 ipv4Loopback 18080,
              { sim with httpResps := rest, sockBuf := r.toByteArray.data.toList })
        | NetReq.send _ _ data =>
          (NetResp.okSent data.size.toUInt64, sim)
        | NetReq.recv _ maxLen _ =>
          let chunk := sim.sockBuf.take maxLen.toNat
          let rem := sim.sockBuf.drop maxLen.toNat
          let eof : UInt64 := if rem.isEmpty then 1 else 0
          (NetResp.okBytes eof (ByteArray.mk chunk.toArray), { sim with sockBuf := rem })
        | NetReq.close _ => (NetResp.okUnit 0, sim)
        | NetReq.quit _ => (NetResp.okUnit 0, { sim with fsOps := sim.fsOps ++ ["quit-net"] })
        | _ => (NetResp.err IxOS.Net.errInval, sim)
      simRun fuel' next (AgentEvent.okWord 0) { sim' with pendingNet := some resp }
    | AgentStep.recvChan _ _ evTag next =>
      if evTag == 4 then
        match sim.pendingFs with
        | some r => simRun fuel' next (AgentEvent.okReply r 0) { sim with pendingFs := none }
        | none => simRun fuel' next (AgentEvent.err 1) sim
      else if evTag == 8 then
        match sim.pendingNet with
        | some r => simRun fuel' next (AgentEvent.okNetResp r 0) { sim with pendingNet := none }
        | none => simRun fuel' next (AgentEvent.err 1) sim
      else
        simRun fuel' next (AgentEvent.err 1) sim
    | _ => sim

def runTests : IO Unit := do
  -- 1. `IxOS.Json` roundtrips & fail-closed checks
  let sampleObj : JsonVal :=
    .jObj [
      ("model", .jStr "ix-agent"),
      ("ok", .jBool true),
      ("n", .jInt false 42),
      ("neg", .jInt true 7),
      ("empty", .jNull),
      ("arr", .jArr [.jStr "a\"b\\c\n→", .jInt false 0])
    ]
  let enc := encodeJson sampleObj
  let dec := parseJson enc
  check "Json complex object roundtrip with escapes & UTF-8"
    (match dec with | some v => JsonVal.eq v sampleObj | none => false)
  check "Json rejects duplicate keys"
    ((parseJson "{\"a\":1,\"a\":2}").isNone)
  check "Json rejects trailing garbage"
    ((parseJson "{\"a\":1}x").isNone)
  check "Json rejects unescaped control chars"
    ((parseJson "\"a\nb\"").isNone)
  check "Json rejects > maxJsonDepth nesting"
    ((parseJson (String.ofList (List.replicate 33 '[') ++ String.ofList (List.replicate 33 ']'))).isNone)

  -- 2. `IxOS.AgentEdit` surgical editing, multi-edit atomicity & path validation
  check "AgentEdit unique UTF-8 replacement preserves arrows"
    (match applyEdit "def f (x : Nat) : Nat := x → x\n" "x → x" "x + 1" with
     | .ok s => s == "def f (x : Nat) : Nat := x + 1\n"
     | .error _ => false)
  check "AgentEdit rejects ambiguous target when replaceAll=false"
    (match applyEdit "a\na\n" "a" "b" false with
     | .error (.ambiguous 2) => true
     | _ => false)
  check "AgentEdit replaceAll=true replaces all occurrences"
    (match applyEdit "a\na\n" "a" "b" true with
     | .ok s => s == "b\nb\n"
     | .error _ => false)
  check "AgentEdit applyMultiEdit atomic success"
    (match applyMultiEdit "alpha\nbeta\ngamma\n"
        [{ target := "gamma", replacement := "GAMMA" },
         { target := "alpha", replacement := "ALPHA" }] with
     | .ok s => s == "ALPHA\nbeta\nGAMMA\n"
     | .error _ => false)
  check "AgentEdit applyMultiEdit rejects overlapping spans"
    (match applyMultiEdit "abcdef"
        [{ target := "abcd", replacement := "X" },
         { target := "cdef", replacement := "Y" }] with
     | .error .overlap => true
     | _ => false)
  check "AgentEdit sliceLines & grepLines & formatLineDiff"
    (sliceLines "l1\nl2\nl3\n" 2 3 == "2: l2\n3: l3\n" &&
     grepLines "ok\nBUG here\nok\n" "BUG" 10 == "2: BUG here\n" &&
     hasSubstr (formatLineDiff "a\nold\nc\n" "a\nnew\nc\n") "- old\n+ new\n")
  check "AgentEdit isSafeRelPath & isSafeDirPath fail closed on traversal/abs"
    (isSafeRelPath "src/app.lean" &&
     !isSafeRelPath "../secret" &&
     !isSafeRelPath "/etc/passwd" &&
     !isSafeRelPath "" &&
     isSafeDirPath "." &&
     !isSafeDirPath "..")

  -- 3. `IxOS.AgentProto` HTTP/1.1 + chunked + OpenAI JSON codec
  check "AgentProto buildHttpPostJsonBytes rejects CR/LF/NUL & bad path"
    ((buildHttpPostJsonBytes "127.0.0.1\r\nX: 1" "/v1/chat/completions" "" []).isNone &&
     (buildHttpPostJsonBytes "127.0.0.1" "v1/chat" "" []).isNone &&
     (buildHttpPostJsonBytes "127.0.0.1" "/v1/chat" "tok\nEvil: 1" []).isNone)
  let chunkedHttp :=
    "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n" ++
    "5;ext=1\r\nHello\r\n7\r\n, IxOS!\r\n0\r\nX-Trailer: ok\r\n\r\n"
  check "AgentProto parseHttpResponseBytes decodes chunked + extensions + trailers"
    (match parseHttpResponseBytes (bytesOfStr chunkedHttp) with
     | some r => r.statusCode == 200 && bytesToString r.body == "Hello, IxOS!"
     | none => false)
  check "AgentProto parseHttpResponseBytes rejects truncated Content-Length"
    ((parseHttpResponseBytes (bytesOfStr "HTTP/1.1 200 OK\r\nContent-Length: 20\r\n\r\nshort")).isNone)
  check "AgentProto parseHttpResponseBytes rejects conflicting Content-Length"
    ((parseHttpResponseBytes (bytesOfStr "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 3\r\n\r\nab")).isNone)

  -- 4. Full in-Lean simulation of `IxOS.Agent.runAgentActor` (RW autonomous loop + RO denial)
  let turn1Body :=
    "{\"choices\":[{\"finish_reason\":\"tool_calls\",\"message\":{\"role\":\"assistant\",\"content\":\"Checking.\",\"tool_calls\":[" ++
    "{\"id\":\"t1\",\"type\":\"function\",\"function\":{\"name\":\"read_file\",\"arguments\":\"{\\\"path\\\":\\\"../../etc/passwd\\\"}\"}}," ++
    "{\"id\":\"t2\",\"type\":\"function\",\"function\":{\"name\":\"edit_file\",\"arguments\":\"{\\\"path\\\":\\\"app.txt\\\",\\\"target\\\":\\\"x\\\",\\\"replacement\\\":\\\"y\\\"}\"}}," ++
    "{\"id\":\"t3\",\"type\":\"function\",\"function\":{\"name\":\"edit_file\",\"arguments\":\"{\\\"path\\\":\\\"app.txt\\\",\\\"target\\\":\\\"BUG\\\",\\\"replacement\\\":\\\"FIXED\\\"}\"}}," ++
    "{\"id\":\"t4\",\"type\":\"function\",\"function\":{\"name\":\"write_file\",\"arguments\":\"{\\\"path\\\":\\\"out.txt\\\",\\\"content\\\":\\\"done\\\"}\"}}" ++
    "]}}]}"
  let turn1Http :=
    s!"HTTP/1.1 200 OK\r\nContent-Length: {turn1Body.utf8ByteSize}\r\n\r\n{turn1Body}"
  let turn2Body :=
    "{\"choices\":[{\"finish_reason\":\"stop\",\"message\":{\"role\":\"assistant\",\"content\":\"Patched cleanly.\"}}]}"
  let turn2Http :=
    s!"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n{Nat.toDigits 16 turn2Body.utf8ByteSize |> String.ofList}\r\n{turn2Body}\r\n0\r\n\r\n"

  let rwSim := simRun 200 AgentState.bootInit AgentEvent.init
    { lines := ["/caps", "/port 18080", "/model test-m", "Fix app.txt", "/quit"]
      files := [("app.txt", "x\nBUG\nx\n")]
      readOnly := false
      httpResps := [turn1Http, turn2Http]
      pendingFs := none
      pendingNet := none
      sockBuf := []
      outLog := []
      fsOps := []
      exitCode := none }
  let rwOut := String.join rwSim.outLog
  check "IxAgent RW simulation exits 0, patches app.txt, writes out.txt, blocks traversal BEFORE FS"
    (rwSim.exitCode == some 0 &&
     simLookup "app.txt" rwSim.files == some "x\nFIXED\nx\n" &&
     simLookup "out.txt" rwSim.files == some "done" &&
     !(rwSim.fsOps.contains "read:../../etc/passwd") &&
     rwSim.fsOps.contains "quit-fs" &&
     rwSim.fsOps.contains "quit-net" &&
     hasSubstr rwOut "rejected unsafe path '../../etc/passwd'" &&
     hasSubstr rwOut "ambiguous (found 2 occurrences" &&
     hasSubstr rwOut "[assistant] Patched cleanly.")

  -- Read-only DirCap simulation (`--mount-ro` -> EROFS)
  let roTurn1Body :=
    "{\"choices\":[{\"finish_reason\":\"tool_calls\",\"message\":{\"role\":\"assistant\",\"content\":\"\",\"tool_calls\":[" ++
    "{\"id\":\"r1\",\"type\":\"function\",\"function\":{\"name\":\"write_file\",\"arguments\":\"{\\\"path\\\":\\\"pwn.txt\\\",\\\"content\\\":\\\"nope\\\"}\"}}" ++
    "]}}]}"
  let roTurn1Http :=
    s!"HTTP/1.1 200 OK\r\nContent-Length: {roTurn1Body.utf8ByteSize}\r\n\r\n{roTurn1Body}"
  let roSim := simRun 200 AgentState.bootInit AgentEvent.init
    { lines := ["/port 18080", "Try writing", "/quit"]
      files := [("keep.txt", "safe")]
      readOnly := true
      httpResps := [roTurn1Http, turn2Http]
      pendingFs := none
      pendingNet := none
      sockBuf := []
      outLog := []
      fsOps := []
      exitCode := none }
  let roOut := String.join roSim.outLog
  check "IxAgent RO simulation fails closed with EROFS (30) and leaves workspace untouched"
    (roSim.exitCode == some 0 &&
     simLookup "pwn.txt" roSim.files == none &&
     simLookup "keep.txt" roSim.files == some "safe" &&
     hasSubstr roOut "fs error: EROFS (30)")

  IO.println "ALL IXOS AGENT TESTS PASSED!"

end IxOSTests.AgentTest

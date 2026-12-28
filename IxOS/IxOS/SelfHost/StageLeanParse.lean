import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.IxeEmit
import Ix.Frontend.Parser.Command
import Ix.Frontend.Circuit.Wire

/-!
# Self-Hosted Lean Frontend Stage F0: Pure-Ix Lean Surface Parser (`StageLeanParse`)

Parses raw UTF-8 Lean source text into canonical `Stx` wire bytes (`encodeSyntaxAcc`),
with zero `Lean.*` compiler dependencies, zero `Std.HashMap`, zero `partial`, zero `unsafe`.

Request wire format:
  `[flags:u8] || [mainNameLen:u16 LE] || [mainNameUtf8] || [sourceUtf8...]`
  - `flags` bit 0 (`0x01`): `seedPrelude` (`1` = seed core prelude)
  - `flags` bit 1 (`0x02`): `strictPollack` (`1` = ban bidi/invisible control characters)

Response payload wire format (`WireBuf.encodeResponse 0 msg payload`):
  `[flags:u8] || [mainNameLen:u16 LE] || [mainNameUtf8] || [stxWireBytes...]`
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageLeanParse

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.IxeEmit
open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Circuit.Wire

def stageLeanParseRun (req : ByteArray) : ByteArray :=
  if req.size < 3 then
    encodeError 2 "lean-parse: request too short"
  else
    let flags := req.get! 0
    match readU16LE req 1 with
    | none => encodeError 2 "lean-parse: truncated main name length"
    | some mainLen =>
      let srcOff := 3 + mainLen
      if srcOff > req.size then
        encodeError 2 "lean-parse: truncated main name"
      else
        let srcLen := req.size - srcOff
        let srcSym := byteArraySliceToSym req srcOff srcLen
        let strictPollack := (flags &&& 2) != 0
        let utf8Ok :=
          if strictPollack then Sym.validateUtf8SourceSafe srcSym
          else Sym.validateUtf8 srcSym
        if !utf8Ok then
          encodeError 1 "lean-parse: invalid UTF-8 or banned control/bidi character in source"
        else
          match parseModuleBytesRaw srcSym defaultParserEnv with
          | none =>
            -- Run error-reporting parser pass to surface an informative syntax diagnostic.
            let inputCtx := InputContext.mkInputContextFromBytes srcSym
            match parseModuleLoop inputCtx defaultParserEnv (ParserState.init inputCtx.bytes) [] parseFuel with
            | .error msg => encodeError 1 s!"lean-parse: {msg}"
            | .ok _ => encodeError 1 "lean-parse: syntax error"
          | some (stx, _) =>
            let stxBytes := byteListToPacked (encodeSyntaxAcc stx .nil)
            let payload := wEmpty (3 + mainLen + stxBytes.size)
            let payload := wAppendSlice payload req 0 srcOff
            let payload := wAppend payload stxBytes
            encodeResponse 0 s!"leanParse: src={srcLen}B stx={stxBytes.size}B" payload

end IxOS.SelfHost.StageLeanParse

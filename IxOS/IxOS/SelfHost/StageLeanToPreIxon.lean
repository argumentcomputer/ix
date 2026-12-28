import IxOS.PreIxon
import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.IxeEmit
import IxOS.SelfHost.LeanToPreIxon
import Ix.Frontend.Parser.Command

/-!
# Self-Hosted Lean Frontend Stage F0: Lean Surface Text → `PreIxon` (`StageLeanToPreIxon`)

Parses raw UTF-8 Lean source text, resolves lexical scopes & expands Lean syntax macros,
and lowers the module to canonical `PreIxon` (`.ixp` binary OR readable S-expr text).

Zero `Ix.Frontend.Elab.*`, zero `Lean.*`, zero `partial`, zero `unsafe`!

Request wire format:
  `[flags:u8] || [mainNameLen:u16 LE] || [mainNameUtf8] || [sourceUtf8...]`
  - `flags` bit 0 (`0x01`): `seedPrelude` (forwarded to Stage F1)
  - `flags` bit 1 (`0x02`): `strictPollack` (`1` = ban bidi/invisible control characters)
  - `flags` bit 2 (`0x04`): `emitRawIxp` (`1` = return raw `.ixp` bytes only, no stage header)
  - `flags` bit 3 (`0x08`): `showPreSexpr` (`1` = return readable UTF-8 `PreIxon` S-expr text)
  - `flags` bit 4 (`0x10`): `inputIsSexpr` (`1` = parse `PreIxon` S-expr directly without Lean parser)

Response payload wire format (`WireBuf.encodeResponse 0 msg payload`):
  - If `showPreSexpr` (`flags &&& 8 != 0`): raw UTF-8 `PreIxon.printPreModule` text (+ newline).
  - Else if `emitRawIxp` (`flags &&& 4 != 0`): raw canonical `.ixp` (`"IXPR"\x01...`) bytes.
  - Else (pipeline mode to Stage F1):
    `[flags:u8] || [mainNameLen:u16 LE] || [mainNameUtf8] || [ixpBytes...]`
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageLeanToPreIxon

open IxOS.PreIxon
open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.IxeEmit
open IxOS.SelfHost.LeanToPreIxon
open Ix.Frontend
open Ix.Frontend.Parser

def stageLeanToPreIxonRun (req : ByteArray) : ByteArray :=
  if req.size < 3 then
    encodeError 2 "lean-to-preixon: request too short"
  else
    let flags := req.get! 0
    match readU16LE req 1 with
    | none => encodeError 2 "lean-to-preixon: truncated main name length"
    | some mainLen =>
      let srcOff := 3 + mainLen
      if srcOff > req.size then
        encodeError 2 "lean-to-preixon: truncated main name"
      else
        let srcLen := req.size - srcOff
        let strictPollack := (flags &&& 2) != 0
        let emitRawIxp    := (flags &&& 4) != 0
        let showPreSexpr  := (flags &&& 8) != 0
        let inputIsSexpr  := (flags &&& 16) != 0
        let preModRes : Except String PreModule :=
          if inputIsSexpr then
            match String.fromUTF8? (req.extract srcOff req.size) with
            | none => .error "invalid UTF-8 in PreIxon S-expr input"
            | some s => parsePreModule s
          else
            let srcSym := byteArraySliceToSym req srcOff srcLen
            let utf8Ok :=
              if strictPollack then Sym.validateUtf8SourceSafe srcSym
              else Sym.validateUtf8 srcSym
            if !utf8Ok then
              .error "invalid UTF-8 or banned control/bidi character in source"
            else
              match parseModuleBytesRaw srcSym defaultParserEnv with
              | none =>
                let inputCtx := InputContext.mkInputContextFromBytes srcSym
                match parseModuleLoop inputCtx defaultParserEnv (ParserState.init inputCtx.bytes) [] parseFuel with
                | .error msg => .error msg
                | .ok _ => .error "syntax error"
              | some (stx, _) =>
                leanStxToPreModule stx
        match preModRes with
        | .error err => encodeError 1 s!"lean-to-preixon: {err}"
        | .ok preMod =>
          if showPreSexpr then
            let s := printPreModule preMod ++ "\n"
            let sBytes := s.toUTF8
            encodeResponse 0
              s!"leanToPreIxon: src={srcLen}B decls={preMod.decls.length} sexpr={sBytes.size}B"
              sBytes
          else
            let ixpBytes := encodePreModule preMod
            if emitRawIxp then
              encodeResponse 0
                s!"leanToPreIxon: src={srcLen}B decls={preMod.decls.length} ixp={ixpBytes.size}B"
                ixpBytes
            else
              let payload := wEmpty (3 + mainLen + ixpBytes.size)
              let payload := wAppendSlice payload req 0 srcOff
              let payload := wAppend payload ixpBytes
              encodeResponse 0
                s!"leanToPreIxon: src={srcLen}B decls={preMod.decls.length} ixp={ixpBytes.size}B"
                payload

end IxOS.SelfHost.StageLeanToPreIxon

/-
  Ix.Frontend.Circuit.Entry: Single-Source Pure Lean Frontend Verifiers.

  Pure, total, IO-placeholder-free frontend verifiers over `Wire.ByteList` using
  real BLAKE3 (`blake3HashWords` / parameterized `hashWords`), fail-closed on
  every flag and kind (`E2`).

  The certified 17-argument `IxCCAiur.IxVM.VerifyParams` (`d0..d15 : Nat`) circuit
  entrypoints live in `IxCCAiur/IxCCAiur/Frontend/Entry.lean`, reusing
  `ParamsEntrySound` and `IxCCAiur.IxVM.blake3PureWords` (`blake3.hash_words`).

  Zero `Ix.Compile.CircuitContract`, zero `Aiur`, zero `Std.HashMap`, zero `partial`/`unsafe`.
  Circuit scheduling directives live in sidecar `Ix/Frontend/Circuit/Schedule.lean`
  (0 Ixon content-address mutation).
-/
module

public import Ix.Frontend.Circuit.Wire
public import Ix.Frontend.Elab.CorePure

@[expose] public section

set_option autoImplicit false

namespace Ix.Frontend.Circuit.Entry

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Circuit.Wire

/-- Pure parameterized parse verifier core: authenticates `srcBytes` against `claim.sourceAddr`,
    fails closed on every unsupported flag (`kind ≠ 0`, `seedPrelude`, `hasImports`, `hasSyntax`,
    `hasExports`), validates strict UTF-8, runs `parseModuleBytesRaw`, and checks `outputAddr`. -/
@[inline] def verifyParseWith (hashWords : Wire.ByteList → DigestWords)
    (claimBytes srcBytes : Wire.ByteList) : Nat :=
  let claim := parseElabClaim claimBytes
  if !claim.ok || !Nat.beq claim.kind 0 || claim.seedPrelude ||
     claim.hasImports || claim.hasSyntax || claim.hasExports then 0
  else if !digestWordsEq (hashWords srcBytes) claim.sourceAddr then 0
  else
    let srcSym := wireToSym srcBytes
    if !Sym.validateUtf8 srcSym then 0
    else
      match parseModuleBytesRaw srcSym defaultParserEnv with
      | none => 0
      | some (stx, _) =>
        if digestWordsEq (hashWords (encodeSyntaxAcc stx .nil)) claim.outputAddr then 1 else 0

/-- **Parse-only pure verifier (`IxFrontend::verify_parse`)**:
    Verifies serialized `ElabClaim` bytes (`claimBytes`) and UTF-8 source bytes (`srcBytes`)
    using real pure BLAKE3 (`blake3HashWords`). Zero IO placeholders.
    For the certified `IxCCAiur.IxVM.VerifyParams` circuit entrypoint, see
    `IxCCAiur.Frontend.verifyParsePure`. -/
def verifyParse (claimBytes srcBytes : Wire.ByteList) : Nat :=
  verifyParseWith blake3HashWords claimBytes srcBytes

/-- Pure parameterized elaboration verifier core: authenticates `srcBytes` against `claim.sourceAddr`,
    fails closed on `hasImports` and unknown kinds/flags, validates strict UTF-8, parses,
    and checks `kind = 0` (`parseOnly`) or `kind = 1` (`alphaEnv`, with optional `syntaxAddr` and `exportsAddr`). -/
@[inline] def verifyElabWith (hashWords : Wire.ByteList → DigestWords)
    (claimBytes srcBytes : Wire.ByteList) : Nat :=
  let claim := parseElabClaim claimBytes
  if !claim.ok || claim.hasImports then 0
  else if !digestWordsEq (hashWords srcBytes) claim.sourceAddr then 0
  else
    let srcSym := wireToSym srcBytes
    if !Sym.validateUtf8 srcSym then 0
    else
      match parseModuleBytesRaw srcSym defaultParserEnv with
      | none => 0
      | some (stx, _) =>
        if Nat.beq claim.kind 0 then
          if claim.seedPrelude || claim.hasSyntax || claim.hasExports then 0
          else if digestWordsEq (hashWords (encodeSyntaxAcc stx .nil)) claim.outputAddr then 1 else 0
        else if Nat.beq claim.kind 1 then
          let stxOk :=
            if claim.hasSyntax then
              digestWordsEq (hashWords (encodeSyntaxAcc stx .nil)) claim.syntaxAddr
            else true
          if !stxOk then 0
          else
            match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
            | .error _ => 0
            | .ok elabEnv =>
              match encodeAlphaEnv? elabEnv with
              | none => 0
              | some alphaBytes =>
                let outOk := digestWordsEq (hashWords alphaBytes) claim.outputAddr
                if !outOk then 0
                else if claim.hasExports then
                  match encodeExportsWith? hashWords elabEnv with
                  | none => 0
                  | some expBytes =>
                    if digestWordsEq (hashWords expBytes) claim.exportsAddr then 1 else 0
                else 1
        else
          0

/-- **Full elaboration pure verifier (`IxFrontend::verify_elab`)**:
    Verifies serialized `ElabClaim` bytes (`claimBytes`) and UTF-8 source bytes (`srcBytes`)
    using real pure BLAKE3 (`blake3HashWords`). Zero IO placeholders.
    For the certified `IxCCAiur.IxVM.VerifyParams` circuit entrypoint, see
    `IxCCAiur.Frontend.verifyElabPure`. -/
def verifyElab (claimBytes srcBytes : Wire.ByteList) : Nat :=
  verifyElabWith blake3HashWords claimBytes srcBytes

/-- Pure parameterized compositional syntax-to-environment verifier core:
    fails closed on `kind ≠ 1`, `!hasSyntax`, `hasImports`, or non-zero `sourceAddr`;
    authenticates `stxBytes` against `claim.syntaxAddr`, decodes `Stx`, runs
    `elabModuleSyntaxCorePure`, and checks `outputAddr` (and `exportsAddr` if set). -/
@[inline] def verifyElabStxWith (hashWords : Wire.ByteList → DigestWords)
    (claimBytes stxBytes : Wire.ByteList) : Nat :=
  let claim := parseElabClaim claimBytes
  if !claim.ok || !Nat.beq claim.kind 1 || !claim.hasSyntax ||
     claim.hasImports || !digestWordsEq claim.sourceAddr zeroDigestWords then 0
  else if !digestWordsEq (hashWords stxBytes) claim.syntaxAddr then 0
  else
    match decodeSyntax stxBytes with
    | none => 0
    | some stx =>
      match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
      | .error _ => 0
      | .ok elabEnv =>
        match encodeAlphaEnv? elabEnv with
        | none => 0
        | some alphaBytes =>
          let outOk := digestWordsEq (hashWords alphaBytes) claim.outputAddr
          if !outOk then 0
          else if claim.hasExports then
            match encodeExportsWith? hashWords elabEnv with
            | none => 0
            | some expBytes =>
              if digestWordsEq (hashWords expBytes) claim.exportsAddr then 1 else 0
          else 1

/-- **Compositional elaboration-from-syntax pure verifier (`IxFrontend::verify_elab_stx`)**:
    Verifies serialized `ElabClaim` bytes (`claimBytes`) and canonical `Stx` bytes (`stxBytes`)
    using real pure BLAKE3 (`blake3HashWords`). Zero IO placeholders.
    For the certified `IxCCAiur.IxVM.VerifyParams` circuit entrypoint, see
    `IxCCAiur.Frontend.verifyElabStxPure`. -/
def verifyElabStx (claimBytes stxBytes : Wire.ByteList) : Nat :=
  verifyElabStxWith blake3HashWords claimBytes stxBytes

end Ix.Frontend.Circuit.Entry

end

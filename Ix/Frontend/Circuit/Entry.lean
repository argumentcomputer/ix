/-
  Ix.Frontend.Circuit.Entry: Single-Source Lean → Ix → Aiur Frontend Entrypoints.

  Compiles the real, general Lean-written `Ix.Frontend` (parser, scope, Tarjan SCC
  scheduler, elaborator, canonicalizer, auxgen, tactics) directly to Aiur via
  `IxCCAiur` under the exact 8-field Goldilocks public claim-digest ABI
  (`d0 .. d7 : Nat`, matching `IxVM::verify_claim` and `Ix.DynamicLink.CodecTag.ixonAddrSingle`).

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

/-- **Parse-only entrypoint (`IxFrontend::verify_parse`)**:
    1. Reads & BLAKE3-authenticates `ElabClaim` from channel 0 against `[d0..d7]`.
    2. Fails closed on every unsupported flag (`kind ≠ 0`, `seedPrelude`, `hasImports`,
       `hasSyntax`, `hasExports`).
    3. Reads & BLAKE3-authenticates UTF-8 source bytes from channel 4 against `claim.sourceAddr`.
    4. Decodes strict UTF-8 and runs the real Lean `Ix.Frontend.Parser.parseModuleBytesRaw`.
    5. Hashes the parsed `Stx` tree via `blake3HashWords` and checks `== claim.outputAddr`.
    Returns `1` iff valid, `0` otherwise. -/
def verifyParse (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let claim := parseElabClaim claimBytes
  if !claim.ok then 0
  else
    let srcBytes := ioReadAuthChannel 4 claim.sourceAddr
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
              let outOk := digestWordsEq (hashWords (encodeAlphaEnv elabEnv)) claim.outputAddr
              if !outOk then 0
              else if claim.hasExports then
                if digestWordsEq (hashWords (encodeExportsWith hashWords elabEnv)) claim.exportsAddr then 1 else 0
              else 1
        else
          0

/-- **Full elaboration entrypoint (`IxFrontend::verify_elab`)**:
    1. Reads & BLAKE3-authenticates `ElabClaim` from channel 0 against `[d0..d7]`.
    2. Fails closed on `hasImports` (unsupported without an authenticated imports witness).
    3. Reads & BLAKE3-authenticates UTF-8 source bytes from channel 4 against `claim.sourceAddr`.
    4. Validates strict UTF-8 and runs `Ix.Frontend.Parser.parseModuleBytesRaw`.
    5. Dispatches on `claim.kind`:
       - `0` (`.parseOnly`): fails closed on `seedPrelude`, `hasSyntax`, `hasExports`;
         checks `hashSyntaxWords stx == claim.outputAddr`.
       - `1` (`.alphaEnv`): checks `claim.syntaxAddr` when `hasSyntax`, runs
         `Ix.Frontend.Elab.elabModuleSyntaxCorePure stx .empty claim.seedPrelude`,
         checks `hashAlphaEnvWords elabEnv == claim.outputAddr`, and checks
         `claim.exportsAddr` when `hasExports`.
    Returns `1` iff valid, `0` otherwise. -/
def verifyElab (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let claim := parseElabClaim claimBytes
  if !claim.ok then 0
  else
    let srcBytes := ioReadAuthChannel 4 claim.sourceAddr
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
        let outOk := digestWordsEq (hashWords (encodeAlphaEnv elabEnv)) claim.outputAddr
        if !outOk then 0
        else if claim.hasExports then
          if digestWordsEq (hashWords (encodeExportsWith hashWords elabEnv)) claim.exportsAddr then 1 else 0
        else 1

/-- **Compositional elaboration-from-syntax entrypoint (`IxFrontend::verify_elab_stx`)**:
    Composes cryptographically with `verifyParse` via `claim.syntaxAddr`:
    1. Reads & BLAKE3-authenticates `ElabClaim` from channel 0 against `[d0..d7]`.
    2. Fails closed on `kind ≠ 1`, `!hasSyntax`, `hasImports`, or non-zero `sourceAddr`
       (since `verifyElabStx` does not authenticate UTF-8 source text, `sourceAddr` must be zero).
    3. Reads & BLAKE3-authenticates canonical `Stx` bytes from channel 5 against `claim.syntaxAddr`.
    4. Decodes `Stx` via `decodeSyntax` (zero Parser in circuit closure!).
    5. Runs `elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude`.
    6. Checks `hashAlphaEnvWords elabEnv == claim.outputAddr` (and `exportsAddr` if set).
    Returns `1` iff valid, `0` otherwise. -/
def verifyElabStx (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let claim := parseElabClaim claimBytes
  if !claim.ok then 0
  else
    let stxBytes := ioReadAuthChannel 5 claim.syntaxAddr
    verifyElabStxWith blake3HashWords claimBytes stxBytes

end Ix.Frontend.Circuit.Entry

end

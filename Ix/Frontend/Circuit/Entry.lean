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

/-- **Parse-only entrypoint (`IxFrontend::verify_parse`)**:
    1. Reads & BLAKE3-authenticates `ElabClaim` from channel 0 against `[d0..d7]`.
    2. Reads & BLAKE3-authenticates UTF-8 source bytes from channel 4 against `claim.sourceAddr`.
    3. Decodes strict UTF-8 and runs the real Lean `Ix.Frontend.Parser.parseModuleBytesRaw`.
    4. Hashes the parsed `Stx` tree via `blake3HashWords` and checks `== claim.outputAddr`.
    Returns `1` iff valid, `0` otherwise. -/
def verifyParse (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let claim := parseElabClaim claimBytes
  if !claim.ok || !Nat.beq claim.kind 0 then 0
  else
    let srcBytes := wireToSym (ioReadAuthChannel 4 claim.sourceAddr)
    if !Sym.validateUtf8 srcBytes then 0
    else
      match parseModuleBytesRaw srcBytes defaultParserEnv with
      | none => 0
      | some (stx, _) =>
        if digestWordsEq (hashSyntaxWords stx) claim.outputAddr then 1 else 0

/-- **Full elaboration entrypoint (`IxFrontend::verify_elab`)**:
    1. Reads & BLAKE3-authenticates `ElabClaim` from channel 0 against `[d0..d7]`.
    2. Reads & BLAKE3-authenticates UTF-8 source bytes from channel 4 against `claim.sourceAddr`.
    3. Validates strict UTF-8 and runs `Ix.Frontend.Parser.parseModuleBytesRaw`.
    4. Dispatches on `claim.kind`:
       - `0` (`.parseOnly`): checks `hashSyntaxWords stx == claim.outputAddr`.
       - `1` (`.alphaEnv`): optionally checks `claim.syntaxAddr`, runs
         `Ix.Frontend.Elab.elabModuleSyntaxCore stx .empty claim.seedPrelude`,
         checks `hashAlphaEnvWords elabEnv == claim.outputAddr`, and optionally
         checks `claim.exportsAddr` (generic content-addressed name → address map).
    Returns `1` iff valid, `0` otherwise. -/
def verifyElab (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let claim := parseElabClaim claimBytes
  if !claim.ok then 0
  else
    let srcBytes := wireToSym (ioReadAuthChannel 4 claim.sourceAddr)
    if !Sym.validateUtf8 srcBytes then 0
    else
      match parseModuleBytesRaw srcBytes defaultParserEnv with
      | none => 0
      | some (stx, _) =>
        if Nat.beq claim.kind 0 then
          if digestWordsEq (hashSyntaxWords stx) claim.outputAddr then 1 else 0
        else if Nat.beq claim.kind 1 then
          let stxOk :=
            if claim.hasSyntax then digestWordsEq (hashSyntaxWords stx) claim.syntaxAddr
            else true
          if !stxOk then 0
          else
            match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
            | .error _ => 0
            | .ok elabEnv =>
              let outOk := digestWordsEq (hashAlphaEnvWords elabEnv) claim.outputAddr
              if !outOk then 0
              else if claim.hasExports then
                if digestWordsEq (hashExportsWords elabEnv) claim.exportsAddr then 1 else 0
              else 1
        else
          0

/-- **Compositional elaboration-from-syntax entrypoint (`IxFrontend::verify_elab_stx`)**:
    Composes cryptographically with `verifyParse` via `claim.syntaxAddr`:
    1. Reads & BLAKE3-authenticates `ElabClaim` from channel 0 against `[d0..d7]`.
    2. Reads & BLAKE3-authenticates canonical `Stx` bytes from channel 5 against `claim.syntaxAddr`.
    3. Decodes `Stx` via `decodeSyntax` (zero Parser in circuit closure!).
    4. Runs `elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude`.
    5. Checks `hashAlphaEnvWords elabEnv == claim.outputAddr` (and `exportsAddr` if set).
    Returns `1` iff valid, `0` otherwise. -/
def verifyElabStx (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let claim := parseElabClaim claimBytes
  if !claim.ok || !Nat.beq claim.kind 1 || !claim.hasSyntax then 0
  else
    let stxBytes := ioReadAuthChannel 5 claim.syntaxAddr
    match decodeSyntax stxBytes with
    | none => 0
    | some stx =>
      match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
      | .error _ => 0
      | .ok elabEnv =>
        let outOk := digestWordsEq (hashAlphaEnvWords elabEnv) claim.outputAddr
        if !outOk then 0
        else if claim.hasExports then
          if digestWordsEq (hashExportsWords elabEnv) claim.exportsAddr then 1 else 0
        else 1

end Ix.Frontend.Circuit.Entry

end

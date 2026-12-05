import IxCCAiur.IxVM.PureVerify
import Ix.Frontend.Circuit.Wire
import Ix.Frontend.Elab.CorePure

/-! # Pure First-Order `VerifyParams` Frontend Circuit Entrypoints (`IxCCAiur.Frontend.Entry`)

Pure, total, Mathlib-free, IO-placeholder-free frontend verifiers over `IxCCAiur.IxVM.VerifyParams`
under the exact 9-argument certified `--params-entry` ABI (`p : VerifyParams`, `d0..d7 : Nat`):

* **Zero IO placeholders / zero fake BLAKE3:** Every prover-supplied byte stream enters via
  `IxCCAiur.IxVM.VerifyParams` (`p.claim` for serialized `ElabClaim`, `p.blobs` for UTF-8 `.ix`
  source bytes and canonical `Stx` streams), authenticated via `Store.readClaim` and
  `Store.readBlob` using `IxCCAiur.IxVM.blake3PureWords` (bound to `blake3.hash_words` and
  proved equivalent to `Aiur.Library.Blake3.hashModel` in `CertifiedBindings23.lean:306`).
* **Fail-closed (`E2`):** Every unsupported flag or kind (`hasImports`, `seedPrelude`/`hasSyntax`/
  `hasExports` on `parseOnly`, non-zero `sourceAddr` on `verifyElabStxPure`, unknown `kind`)
  unconditionally returns `0`.
* **Compositional (`verifyParsePure` + `verifyElabStxPure`):** `verifyParsePure` binds
  `sourceAddr` to canonical `Stx` digest `outputAddr`; `verifyElabStxPure` takes that `Stx`
  digest in `syntaxAddr` (with `sourceAddr = 0`, zero Parser in closure) and binds it to
  `alphaEnv` digest `outputAddr` (and optional `exportsAddr`). -/

set_option autoImplicit false

namespace IxCCAiur.Frontend

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open IxCCAiur.IxVM

/-! ## Section 1: Monomorphic ByteList & DigestWords Conversions -/

/-- Convert frontend `Wire.ByteList` to `IxCCAiur.IxVM.Wire.ByteList` (for `blake3PureWords`). -/
def toIxvmByteList : Ix.Frontend.Circuit.Wire.ByteList → IxCCAiur.IxVM.Wire.ByteList
  | .nil => .nil
  | .cons b rest => .cons b (toIxvmByteList rest)

/-- Convert `IxCCAiur.IxVM.Wire.ByteList` to frontend `Wire.ByteList`. -/
def ofIxvmByteList : IxCCAiur.IxVM.Wire.ByteList → Ix.Frontend.Circuit.Wire.ByteList
  | .nil => .nil
  | .cons b rest => .cons b (ofIxvmByteList rest)

/-- Convert `IxCCAiur.IxVM.Wire.ByteList` directly to `Ix.Frontend.Sym` (single pass). -/
def ixvmWireToSym : IxCCAiur.IxVM.Wire.ByteList → Ix.Frontend.Sym
  | .nil => .nil
  | .cons b rest => .cons b (ixvmWireToSym rest)

/-- Convert `Ix.Frontend.Circuit.Wire.DigestWords` to `IxCCAiur.IxVM.Wire.DigestWords`. -/
@[inline] def ofFeDigest (d : Ix.Frontend.Circuit.Wire.DigestWords) :
    IxCCAiur.IxVM.Wire.DigestWords :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Convert `IxCCAiur.IxVM.Wire.DigestWords` to `Ix.Frontend.Circuit.Wire.DigestWords`. -/
@[inline] def toFeDigest (d : IxCCAiur.IxVM.Wire.DigestWords) :
    Ix.Frontend.Circuit.Wire.DigestWords :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Pure BLAKE3 over frontend `Wire.ByteList` routed directly through the certified
    `IxCCAiur.IxVM.blake3PureWords` (`blake3.hash_words`) boundary. -/
def blake3FeWords (bs : Ix.Frontend.Circuit.Wire.ByteList) :
    IxCCAiur.IxVM.Wire.DigestWords :=
  IxCCAiur.IxVM.blake3PureWords (toIxvmByteList bs)

/-- First-order canonical exports serializer using `blake3FeWords` directly (zero closures). -/
def encodeExportsListPure :
    List (Ix.Name × Ix.ConstantInfo) → Ix.Frontend.Circuit.Wire.ByteList →
    Ix.Frontend.Circuit.Wire.ByteList
  | [], tail => tail
  | (nm, ci) :: rest, tail =>
    let cDig := toFeDigest (blake3FeWords (Ix.Frontend.Circuit.Wire.encodeConstantAcc ci .nil))
    Ix.Frontend.Circuit.Wire.encodeNameAcc nm
      (Ix.Frontend.Circuit.Wire.encodeDigestWordsAcc cDig (encodeExportsListPure rest tail))

/-- Canonical exports wire byte list matching `Ix.Frontend.Circuit.Wire.encodeExportsWith`. -/
def encodeExportsPure (env : IxElabEnv) : Ix.Frontend.Circuit.Wire.ByteList :=
  let entries := Ix.Frontend.Circuit.Wire.nameMapToListAcc env.consts []
  .cons 0x45 (Ix.Frontend.Circuit.Wire.encodeVarNat entries.length
    (encodeExportsListPure entries .nil))

/-! ## Section 2: Certified `VerifyParams` Circuit Entrypoints -/

/-- **Parse-only certified entrypoint (`IxCCAiur.Frontend.verifyParsePure`)**:
    1. Indexes `p : VerifyParams` and BLAKE3-authenticates `p.claim` against `[d0..d7]`.
    2. Parses `ElabClaim` and fails closed on `kind ≠ 0` or any flag
       (`seedPrelude`, `hasImports`, `hasSyntax`, `hasExports`).
    3. BLAKE3-authenticates UTF-8 source bytes from `p.blobs` against `claim.sourceAddr`.
    4. Validates strict RFC 3629 UTF-8 and runs `parseModuleBytesRaw` (`parseFuel = 2^55`).
    5. Checks `blake3PureWords (toIxvmByteList (encodeSyntaxAcc stx .nil)) == claim.outputAddr`.
    Returns `1` iff valid, `0` otherwise. -/
def verifyParsePure (p : IxCCAiur.IxVM.VerifyParams)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let s := p.index
  match s.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => 0
  | some claimIxvm =>
    let claim := Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList claimIxvm)
    if !claim.ok || !Nat.beq claim.kind 0 || claim.seedPrelude ||
       claim.hasImports || claim.hasSyntax || claim.hasExports then 0
    else
      match s.readBlob (ofFeDigest claim.sourceAddr) with
      | none => 0
      | some srcIxvm =>
        let srcSym := ixvmWireToSym srcIxvm
        if !Sym.validateUtf8 srcSym then 0
        else
          match parseModuleBytesRaw srcSym defaultParserEnv with
          | none => 0
          | some (stx, _) =>
            let outDig := blake3FeWords (Ix.Frontend.Circuit.Wire.encodeSyntaxAcc stx .nil)
            if IxCCAiur.IxVM.Wire.digestWordsEq outDig (ofFeDigest claim.outputAddr) then 1 else 0

/-- **Full elaboration certified entrypoint (`IxCCAiur.Frontend.verifyElabPure`)**:
    1. Indexes `p : VerifyParams` and BLAKE3-authenticates `p.claim` against `[d0..d7]`.
    2. Fails closed on `!claim.ok || claim.hasImports`.
    3. BLAKE3-authenticates UTF-8 source bytes from `p.blobs` against `claim.sourceAddr`.
    4. Validates strict RFC 3629 UTF-8 and runs `parseModuleBytesRaw` (`parseFuel = 2^55`).
    5. Dispatches on `claim.kind`:
       - `0` (`.parseOnly`): fails closed on `seedPrelude`/`hasSyntax`/`hasExports`;
         checks `outputAddr`.
       - `1` (`.alphaEnv`): checks `syntaxAddr` (when `hasSyntax`), runs
         `elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude`, checks
         `outputAddr`, and checks `exportsAddr` (when `hasExports`).
       - Otherwise: returns `0`. -/
def verifyElabPure (p : IxCCAiur.IxVM.VerifyParams)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let s := p.index
  match s.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => 0
  | some claimIxvm =>
    let claim := Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList claimIxvm)
    if !claim.ok || claim.hasImports then 0
    else
      match s.readBlob (ofFeDigest claim.sourceAddr) with
      | none => 0
      | some srcIxvm =>
        let srcSym := ixvmWireToSym srcIxvm
        if !Sym.validateUtf8 srcSym then 0
        else
          match parseModuleBytesRaw srcSym defaultParserEnv with
          | none => 0
          | some (stx, _) =>
            if Nat.beq claim.kind 0 then
              if claim.seedPrelude || claim.hasSyntax || claim.hasExports then 0
              else
                let outDig := blake3FeWords (Ix.Frontend.Circuit.Wire.encodeSyntaxAcc stx .nil)
                if IxCCAiur.IxVM.Wire.digestWordsEq outDig (ofFeDigest claim.outputAddr) then 1 else 0
            else if Nat.beq claim.kind 1 then
              let stxOk :=
                if claim.hasSyntax then
                  let stxDig := blake3FeWords (Ix.Frontend.Circuit.Wire.encodeSyntaxAcc stx .nil)
                  IxCCAiur.IxVM.Wire.digestWordsEq stxDig (ofFeDigest claim.syntaxAddr)
                else true
              if !stxOk then 0
              else
                match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
                | .error _ => 0
                | .ok elabEnv =>
                  let outDig := blake3FeWords (Ix.Frontend.Circuit.Wire.encodeAlphaEnv elabEnv)
                  if !IxCCAiur.IxVM.Wire.digestWordsEq outDig (ofFeDigest claim.outputAddr) then 0
                  else if claim.hasExports then
                    let expDig := blake3FeWords (encodeExportsPure elabEnv)
                    if IxCCAiur.IxVM.Wire.digestWordsEq expDig (ofFeDigest claim.exportsAddr) then 1 else 0
                  else 1
            else 0

/-- **Compositional elaboration-from-syntax certified entrypoint (`IxCCAiur.Frontend.verifyElabStxPure`)**:
    1. Indexes `p : VerifyParams` and BLAKE3-authenticates `p.claim` against `[d0..d7]`.
    2. Fails closed on `kind ≠ 1`, `!hasSyntax`, `hasImports`, or non-zero `sourceAddr`.
    3. BLAKE3-authenticates canonical `Stx` wire bytes from `p.blobs` against `claim.syntaxAddr`.
    4. Decodes `Stx` via `decodeSyntax` (zero Parser in circuit closure!).
    5. Runs `elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude` and checks
       `outputAddr` (and `exportsAddr` when `hasExports`). -/
def verifyElabStxPure (p : IxCCAiur.IxVM.VerifyParams)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let s := p.index
  match s.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => 0
  | some claimIxvm =>
    let claim := Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList claimIxvm)
    if !claim.ok || !Nat.beq claim.kind 1 || !claim.hasSyntax ||
       claim.hasImports ||
       !Ix.Frontend.Circuit.Wire.digestWordsEq claim.sourceAddr
         Ix.Frontend.Circuit.Wire.zeroDigestWords then 0
    else
      match s.readBlob (ofFeDigest claim.syntaxAddr) with
      | none => 0
      | some stxIxvm =>
        match Ix.Frontend.Circuit.Wire.decodeSyntax (ofIxvmByteList stxIxvm) with
        | none => 0
        | some stx =>
          match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
          | .error _ => 0
          | .ok elabEnv =>
            let outDig := blake3FeWords (Ix.Frontend.Circuit.Wire.encodeAlphaEnv elabEnv)
            if !IxCCAiur.IxVM.Wire.digestWordsEq outDig (ofFeDigest claim.outputAddr) then 0
            else if claim.hasExports then
              let expDig := blake3FeWords (encodeExportsPure elabEnv)
              if IxCCAiur.IxVM.Wire.digestWordsEq expDig (ofFeDigest claim.exportsAddr) then 1 else 0
            else 1

end IxCCAiur.Frontend

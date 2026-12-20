import IxCCAiur.IxVM.PureVerify
import Ix.Frontend.Circuit.Wire
import Ix.Frontend.Circuit.IxonLite
import Ix.Frontend.Elab.CorePure

/-! # Pure First-Order `VerifyParams` Frontend Circuit Entrypoints (`IxCCAiur.Frontend.Entry`)

Pure, total, Mathlib-free, IO-placeholder-free frontend verifiers over `IxCCAiur.IxVM.VerifyParams`
under the exact 9-argument certified `--params-entry` ABI (`p : VerifyParams`, `d0..d7 : Nat`):

* **Zero IO placeholders / zero fake BLAKE3:** Every prover-supplied byte stream enters via
  `IxCCAiur.IxVM.VerifyParams` (`p.claim` for serialized `ElabClaim`, `p.blobs` for UTF-8 `.ix`
  source bytes and canonical `Stx` streams), authenticated via `Store.readClaim` and
  `Store.readBlob` using `IxCCAiur.IxVM.blake3PureWords` (bound to `blake3.hash_words` and
  proved equivalent to `Aiur.Library.Blake3.hashModel` via
  `CertifiedBindings23.blake3PureWords_eq_hashModel`).
* **Fail-closed:** Every unsupported flag or kind (`hasImports`, `seedPrelude`/`hasSyntax`/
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
  | .cons b rest => .cons (Nat.sub (Nat.add b 1) 1) (toIxvmByteList rest)

/-- Convert `IxCCAiur.IxVM.Wire.ByteList` to frontend `Wire.ByteList`. -/
def ofIxvmByteList : IxCCAiur.IxVM.Wire.ByteList → Ix.Frontend.Circuit.Wire.ByteList
  | .nil => .nil
  | .cons b rest => .cons b (ofIxvmByteList rest)

/-- Convert `IxCCAiur.IxVM.Wire.ByteList` directly to `Ix.Frontend.Sym` (single pass). -/
def ixvmWireToSym : IxCCAiur.IxVM.Wire.ByteList → Ix.Frontend.Sym
  | .nil => .nil
  | .cons b rest => .cons b (ixvmWireToSym rest)

/-- Convert `Ix.Frontend.Circuit.Wire.DigestWords` to `IxCCAiur.IxVM.Wire.DigestWords`,
    preserving unboxed `.nat` shape for `ParamsEntry` (`u32ShapeOk`) even when upstream
    containers (`Option`/`Prod`/`List`) widen a frontend `DigestWords` word to `.any`. -/
@[inline] def ofFeDigest (d : Ix.Frontend.Circuit.Wire.DigestWords) :
    IxCCAiur.IxVM.Wire.DigestWords :=
  ⟨Nat.sub (Nat.add d.w0 1) 1, Nat.sub (Nat.add d.w1 1) 1,
   Nat.sub (Nat.add d.w2 1) 1, Nat.sub (Nat.add d.w3 1) 1,
   Nat.sub (Nat.add d.w4 1) 1, Nat.sub (Nat.add d.w5 1) 1,
   Nat.sub (Nat.add d.w6 1) 1, Nat.sub (Nat.add d.w7 1) 1⟩

/-- Convert `IxCCAiur.IxVM.Wire.DigestWords` to `Ix.Frontend.Circuit.Wire.DigestWords`. -/
@[inline] def toFeDigest (d : IxCCAiur.IxVM.Wire.DigestWords) :
    Ix.Frontend.Circuit.Wire.DigestWords :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Pure BLAKE3 over frontend `Wire.ByteList` routed directly through the certified
    `IxCCAiur.IxVM.blake3PureWords` (`blake3.hash_words`) boundary. -/
def blake3FeWords (bs : Ix.Frontend.Circuit.Wire.ByteList) :
    IxCCAiur.IxVM.Wire.DigestWords :=
  IxCCAiur.IxVM.blake3PureWords (toIxvmByteList bs)

/-- Pure BLAKE3 returning frontend `Wire.DigestWords` via `blake3.hash_words`. -/
@[inline] def blake3FeDigest (bs : Ix.Frontend.Circuit.Wire.ByteList) :
    Ix.Frontend.Circuit.Wire.DigestWords :=
  toFeDigest (blake3FeWords bs)

/-- First-order fail-closed canonical exports serializer using `blake3FeWords` directly (zero closures). -/
def encodeExportsListPure? :
    List (Ix.Name × Ix.ConstantInfo) → Ix.Frontend.Circuit.Wire.ByteList →
    Option Ix.Frontend.Circuit.Wire.ByteList
  | [], tail => some tail
  | (nm, ci) :: rest, tail =>
    match Ix.Frontend.Circuit.Wire.encodeConstantAcc? ci .nil with
    | none => none
    | some cBytes =>
      match encodeExportsListPure? rest tail with
      | none => none
      | some restBytes =>
        let cDig := toFeDigest (blake3FeWords cBytes)
        some (Ix.Frontend.Circuit.Wire.encodeNameAcc nm
          (Ix.Frontend.Circuit.Wire.encodeDigestWordsAcc cDig restBytes))

/-- Fail-closed canonical exports wire byte list matching `Ix.Frontend.Circuit.Wire.encodeExportsWith?`. -/
def encodeExportsPure? (env : IxElabEnv) : Option Ix.Frontend.Circuit.Wire.ByteList :=
  let entries := Ix.Frontend.Circuit.Wire.nameMapToListAcc env.consts []
  match encodeExportsListPure? entries .nil with
  | none => none
  | some bs => some (.cons 0x45 (Ix.Frontend.Circuit.Wire.encodeVarNat entries.length bs))

/-- Host convenience wrapper for `encodeExportsPure?`. -/
def encodeExportsPure (env : IxElabEnv) : Ix.Frontend.Circuit.Wire.ByteList :=
  (encodeExportsPure? env).getD .nil

/-! ## Section 2: Certified `VerifyParams` Circuit Entrypoints -/

/-- Frontend claims authenticate only the claim and blob channels. In particular,
indexing them must not invoke constant decoding or its kernel-specific intrinsics. -/
def frontendStore (p : VerifyParams) : Store :=
  { claim := p.claim, consts := .empty, blobs := blobTrieOfList .empty p.blobs
    roles := .empty, trees := .empty, recursors := .empty, hints := .empty }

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
  let s := frontendStore p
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
  let s := frontendStore p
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
                  match Ix.Frontend.Circuit.Wire.encodeAlphaEnv? elabEnv with
                  | none => 0
                  | some alphaBytes =>
                    let outDig := blake3FeWords alphaBytes
                    if !IxCCAiur.IxVM.Wire.digestWordsEq outDig (ofFeDigest claim.outputAddr) then 0
                    else if claim.hasExports then
                      match encodeExportsPure? elabEnv with
                      | none => 0
                      | some expBytes =>
                        let expDig := blake3FeWords expBytes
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
  let s := frontendStore p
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
            match Ix.Frontend.Circuit.Wire.encodeAlphaEnv? elabEnv with
            | none => 0
            | some alphaBytes =>
              let outDig := blake3FeWords alphaBytes
              if !IxCCAiur.IxVM.Wire.digestWordsEq outDig (ofFeDigest claim.outputAddr) then 0
              else if claim.hasExports then
                match encodeExportsPure? elabEnv with
                | none => 0
                | some expBytes =>
                  let expDig := blake3FeWords expBytes
                  if IxCCAiur.IxVM.Wire.digestWordsEq expDig (ofFeDigest claim.exportsAddr) then 1 else 0
              else 1

/-- **E12-lite `Ixon` elaboration certified entrypoint (`IxCCAiur.Frontend.verifyElabIxonLitePure`)**:
    Binds UTF-8 Lean surface source all the way to canonical `Ixon` v5 content addresses
    composable with `IxVM` `Check` (`kind = 3`, `.singleConst`) and `CheckEnv` (`kind = 2`,
    `.ixonEnv` canonical `AssumptionTree` Merkle root):
    1. Indexes `p : VerifyParams` and BLAKE3-authenticates `p.claim` against `[d0..d7]`.
    2. Fails closed on `!claim.ok || claim.hasImports`, unknown `kind ∉ {2, 3}`, or
       `hasExports` on `kind = 3`.
    3. BLAKE3-authenticates UTF-8 source bytes from `p.blobs` against `claim.sourceAddr`.
    4. Validates strict RFC 3629 UTF-8 and runs `parseModuleBytesRaw` (`parseFuel = 2^55`).
    5. Checks `syntaxAddr` (when `hasSyntax`), elaborates via `elabModuleSyntaxCorePure`,
       and compiles via `IxonLite.compileClosedEnvLiteWith blake3FeDigest`.
    6. Dispatches on `claim.kind`:
       - `2` (`.ixonEnv`): verifies canonical `AssumptionTree` Merkle root against
         `outputAddr`, and optional `exportsAddr` via `encodeExportsPure?`.
       - `3` (`.singleConst`): verifies final named declaration's canonical `Ixon.Constant`
         content address against `outputAddr`. -/
def verifyElabIxonLitePure (p : IxCCAiur.IxVM.VerifyParams)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let s := frontendStore p
  match s.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => 0
  | some claimIxvm =>
    let claim := Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList claimIxvm)
    if !claim.ok || claim.hasImports then 0
    else if !Nat.beq claim.kind 2 && !Nat.beq claim.kind 3 then 0
    else if Nat.beq claim.kind 3 && claim.hasExports then 0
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
                match Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest elabEnv with
                | .error _ => 0
                | .ok liteEnv =>
                  if Nat.beq claim.kind 2 then
                    match Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith blake3FeDigest liteEnv.claimable with
                    | none => 0
                    | some rootDig =>
                      if !IxCCAiur.IxVM.Wire.digestWordsEq (ofFeDigest rootDig) (ofFeDigest claim.outputAddr) then 0
                      else if claim.hasExports then
                        match encodeExportsPure? elabEnv with
                        | none => 0
                        | some expBytes =>
                          let expDig := blake3FeWords expBytes
                          if IxCCAiur.IxVM.Wire.digestWordsEq expDig (ofFeDigest claim.exportsAddr) then 1 else 0
                      else 1
                  else
                    match Ix.Frontend.Circuit.IxonLite.resolveSingleConstTarget stx liteEnv with
                    | none => 0
                    | some (_, targetAddr) =>
                      if IxCCAiur.IxVM.Wire.digestWordsEq (ofFeDigest targetAddr) (ofFeDigest claim.outputAddr) then 1 else 0

end IxCCAiur.Frontend

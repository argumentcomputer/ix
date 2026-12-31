import IxCCAiur.IxVM.PureVerify
import Ix.Frontend.Circuit.Wire
import Ix.Frontend.Circuit.IxonLite
import Ix.Frontend.Elab.CorePure

/-! # Pure First-Order `VerifyParams` Frontend Circuit Entrypoints (`IxCCAiur.Frontend.Entry`)

Pure, total, Mathlib-free, IO-placeholder-free frontend verifiers over `IxCCAiur.IxVM.VerifyParams`
under the exact 17-argument certified `--params-entry` ABI (`p : VerifyParams`, `d0..d15 : Nat`):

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

/-- Convert `Ix.Frontend.Circuit.Wire.DigestWords` (16 LE `u32` words = 64 B `B2M16`) to
    `IxCCAiur.IxVM.Wire.Addr64`, preserving unboxed `.nat` shape for `ParamsEntry` (`u32ShapeOk`)
    even when upstream containers (`Option`/`Prod`/`List`) widen a frontend `DigestWords` word to `.any`. -/
@[inline] def ofFeDigest (d : Ix.Frontend.Circuit.Wire.DigestWords) :
    IxCCAiur.IxVM.Wire.Addr64 :=
  { lo := ⟨Nat.sub (Nat.add d.w0 1) 1, Nat.sub (Nat.add d.w1 1) 1,
           Nat.sub (Nat.add d.w2 1) 1, Nat.sub (Nat.add d.w3 1) 1,
           Nat.sub (Nat.add d.w4 1) 1, Nat.sub (Nat.add d.w5 1) 1,
           Nat.sub (Nat.add d.w6 1) 1, Nat.sub (Nat.add d.w7 1) 1⟩
    hi := ⟨Nat.sub (Nat.add d.w8 1) 1, Nat.sub (Nat.add d.w9 1) 1,
           Nat.sub (Nat.add d.w10 1) 1, Nat.sub (Nat.add d.w11 1) 1,
           Nat.sub (Nat.add d.w12 1) 1, Nat.sub (Nat.add d.w13 1) 1,
           Nat.sub (Nat.add d.w14 1) 1, Nat.sub (Nat.add d.w15 1) 1⟩ }

/-- Convert `IxCCAiur.IxVM.Wire.Addr64` to 16-word `Ix.Frontend.Circuit.Wire.DigestWords`. -/
@[inline] def toFeDigest (d : IxCCAiur.IxVM.Wire.Addr64) :
    Ix.Frontend.Circuit.Wire.DigestWords :=
  ⟨d.lo.w0, d.lo.w1, d.lo.w2, d.lo.w3, d.lo.w4, d.lo.w5, d.lo.w6, d.lo.w7,
   d.hi.w0, d.hi.w1, d.hi.w2, d.hi.w3, d.hi.w4, d.hi.w5, d.hi.w6, d.hi.w7⟩

/-- Pure 64-byte `B2M16` digest over frontend `Wire.ByteList` routed directly through
    `IxCCAiur.IxVM.b2m16PureAddr64`. -/
def blake3FeWords (bs : Ix.Frontend.Circuit.Wire.ByteList) :
    IxCCAiur.IxVM.Wire.Addr64 :=
  IxCCAiur.IxVM.b2m16PureAddr64 (toIxvmByteList bs)

/-- Pure 64-byte `B2M16` returning frontend `Wire.DigestWords` via `b2m16PureAddr64`. -/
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

/-- **Parse-only certified entrypoint (`IxCCAiur.Frontend.verifyParsePure`)**:
    1. Indexes `p : VerifyParams` and BLAKE3-authenticates `p.claim` against `[d0..d15]`.
    2. Parses `ElabClaim` and fails closed on `kind ≠ 0` or any flag
       (`seedPrelude`, `hasImports`, `hasSyntax`, `hasExports`).
    3. BLAKE3-authenticates UTF-8 source bytes from `p.blobs` against `claim.sourceAddr`.
    4. Validates strict RFC 3629 UTF-8 and runs `parseModuleBytesRaw` (`parseFuel = 2^55`).
    5. Checks `blake3PureWords (toIxvmByteList (encodeSyntaxAcc stx .nil)) == claim.outputAddr`.
    Returns `1` iff valid, `0` otherwise. -/
def verifyParsePure (p : IxCCAiur.IxVM.VerifyParams)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : Nat :=
  let s := p.index
  match s.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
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
            if IxCCAiur.IxVM.Wire.addr64Eq outDig (ofFeDigest claim.outputAddr) then 1 else 0

/-- **Full elaboration certified entrypoint (`IxCCAiur.Frontend.verifyElabPure`)**:
    1. Indexes `p : VerifyParams` and BLAKE3-authenticates `p.claim` against `[d0..d15]`.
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
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : Nat :=
  let s := p.index
  match s.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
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
                if IxCCAiur.IxVM.Wire.addr64Eq outDig (ofFeDigest claim.outputAddr) then 1 else 0
            else if Nat.beq claim.kind 1 then
              let stxOk :=
                if claim.hasSyntax then
                  let stxDig := blake3FeWords (Ix.Frontend.Circuit.Wire.encodeSyntaxAcc stx .nil)
                  IxCCAiur.IxVM.Wire.addr64Eq stxDig (ofFeDigest claim.syntaxAddr)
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
                    if !IxCCAiur.IxVM.Wire.addr64Eq outDig (ofFeDigest claim.outputAddr) then 0
                    else if claim.hasExports then
                      match encodeExportsPure? elabEnv with
                      | none => 0
                      | some expBytes =>
                        let expDig := blake3FeWords expBytes
                        if IxCCAiur.IxVM.Wire.addr64Eq expDig (ofFeDigest claim.exportsAddr) then 1 else 0
                    else 1
            else 0

/-- **Compositional elaboration-from-syntax certified entrypoint (`IxCCAiur.Frontend.verifyElabStxPure`)**:
    1. Indexes `p : VerifyParams` and BLAKE3-authenticates `p.claim` against `[d0..d15]`.
    2. Fails closed on `kind ≠ 1`, `!hasSyntax`, `hasImports`, or non-zero `sourceAddr`.
    3. BLAKE3-authenticates canonical `Stx` wire bytes from `p.blobs` against `claim.syntaxAddr`.
    4. Decodes `Stx` via `decodeSyntax` (zero Parser in circuit closure!).
    5. Runs `elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude` and checks
       `outputAddr` (and `exportsAddr` when `hasExports`). -/
def verifyElabStxPure (p : IxCCAiur.IxVM.VerifyParams)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : Nat :=
  let s := p.index
  match s.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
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
              if !IxCCAiur.IxVM.Wire.addr64Eq outDig (ofFeDigest claim.outputAddr) then 0
              else if claim.hasExports then
                match encodeExportsPure? elabEnv with
                | none => 0
                | some expBytes =>
                  let expDig := blake3FeWords expBytes
                  if IxCCAiur.IxVM.Wire.addr64Eq expDig (ofFeDigest claim.exportsAddr) then 1 else 0
              else 1

/-- **E12-lite `Ixon` elaboration certified entrypoint (`IxCCAiur.Frontend.verifyElabIxonLitePure`)**:
    Binds UTF-8 Lean surface source all the way to canonical `Ixon` v5 content addresses
    composable with `IxVM` `Check` (`kind = 3`, `.singleConst`) and `CheckEnv` (`kind = 2`,
    `.ixonEnv` canonical `AssumptionTree` Merkle root):
    1. Indexes `p : VerifyParams` and BLAKE3-authenticates `p.claim` against `[d0..d15]`.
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
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : Nat :=
  let s := p.index
  match s.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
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
                IxCCAiur.IxVM.Wire.addr64Eq stxDig (ofFeDigest claim.syntaxAddr)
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
                      if !IxCCAiur.IxVM.Wire.addr64Eq (ofFeDigest rootDig) (ofFeDigest claim.outputAddr) then 0
                      else if claim.hasExports then
                        match encodeExportsPure? elabEnv with
                        | none => 0
                        | some expBytes =>
                          let expDig := blake3FeWords expBytes
                          if IxCCAiur.IxVM.Wire.addr64Eq expDig (ofFeDigest claim.exportsAddr) then 1 else 0
                      else 1
                  else
                    match Ix.Frontend.Circuit.IxonLite.resolveSingleConstTarget stx liteEnv with
                    | none => 0
                    | some (_, targetAddr) =>
                      if IxCCAiur.IxVM.Wire.addr64Eq (ofFeDigest targetAddr) (ofFeDigest claim.outputAddr) then 1 else 0

end IxCCAiur.Frontend

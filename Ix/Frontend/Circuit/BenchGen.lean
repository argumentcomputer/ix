/-
  Ix.Frontend.Circuit.BenchGen: Host driver generating canonical `ElabClaim`
  and `.ixi` witness invocations for compiled `IxFrontend::verify_parse` and
  `IxFrontend::verify_elab` circuits (`ixcc_prove --ixvm-io`).
-/
import Ix.Frontend.Circuit.Wire
import Ix.Frontend.Elab.CorePure
import Ix.Ixon.ElabClaim
import Ix.AiurInvocation

set_option autoImplicit false

namespace Ix.Frontend.Circuit.BenchGen

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Circuit.Wire

def tinySource : String :=
  "def id (x : Type) : Type := x"

/-- `FrontendPair.ix` benchmark fixture using `@[...]` mode annotations. -/
def frontendPairSource : String :=
  "namespace Demo\n\nstructure Pair (α : Type) : Type where\n  fst : α\n  snd : α\n\ntheorem swap_fst {α : Type} (a b : α) :\n    Eq (swap (Pair.mk a b)).fst b := by\n  rfl\n\ndef swap {α : Type} (p : Pair α) : Pair α :=\n  let x := p.fst;\n  { fst := p.snd, snd := x }\n\ndef keep {α : Type} (@[unique] x : α) : @[unique] α := x\n\nend Demo\n"

def addrTo32Nats (a : Address) : Array Nat :=
  a.hash.data.map UInt8.toNat

def addrTo8Words (a : Address) : Array Nat :=
  let d := digestWordsOfAddress a
  #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

def bytesToNats (ba : ByteArray) : Array Nat :=
  ba.data.map UInt8.toNat

def hashExportsHost (env : IxElabEnv) : Address :=
  let entries := nameMapToListAcc env.consts []
  let rec encodeExportsHost : List (Ix.Name × Ix.ConstantInfo) → Wire.ByteList → Wire.ByteList
    | [], tail => tail
    | (nm, ci) :: rest, tail =>
      let cAddr := hashByteListHost (encodeConstantAcc ci .nil)
      let cDig := digestWordsOfAddress cAddr
      encodeNameAcc nm (encodeDigestWordsAcc cDig (encodeExportsHost rest tail))
  hashByteListHost (.cons 0x45 (encodeVarNat entries.length (encodeExportsHost entries .nil)))

def writeFixture (outDir name entryName source : String)
    (kind : Ixon.ElabOutputKind) (seedPrelude withSyntax withExports : Bool)
    (includeStxStream : Bool := false) : IO Unit := do
  let srcBytes := source.toUTF8
  let sourceAddr := Address.blake3Pure srcBytes
  let srcList := Sym.ofString source
  if !Sym.validateUtf8 srcList then
    throw (IO.userError s!"{name}: UTF-8 validate failed")
  let (stx, _) ← IO.ofExcept (parseModuleBytesWithEnv srcList defaultParserEnv)
  let stxByteList := encodeSyntaxAcc stx .nil
  let stxBytes := byteListToByteArray stxByteList
  let syntaxAddr := Address.blake3Pure stxBytes
  if syntaxAddr != hashSyntaxHost stx then
    throw (IO.userError s!"{name}: syntaxAddr mismatch")
  if includeStxStream then
    match decodeSyntax stxByteList with
    | none => throw (IO.userError s!"{name}: decodeSyntax failed")
    | some stx' =>
      if hashSyntaxHost stx' != syntaxAddr then
        throw (IO.userError s!"{name}: decodeSyntax round-trip hash mismatch")
  let (outputAddr, exportsAddr?, constCount) ←
    match kind with
    | .parseOnly => pure (syntaxAddr, none, 0)
    | .alphaEnv =>
      let env ← IO.ofExcept (elabModuleSyntax stx IxElabEnv.empty seedPrelude)
      let envCore ← IO.ofExcept (elabModuleSyntaxCorePure stx IxElabEnv.empty seedPrelude)
      let cs := envSortedConsts env
      let outA := hashAlphaEnvHost env
      let outACore := hashAlphaEnvHost envCore
      if outA != outACore then
        throw (IO.userError s!"{name}: CorePure outputAddr mismatch ({outACore} != {outA})")
      let expA := if withExports then some (hashExportsHost env) else none
      if withExports then
        let expACore := some (hashExportsHost envCore)
        if expA != expACore then
          throw (IO.userError s!"{name}: CorePure exportsAddr mismatch")
      pure (outA, expA, cs.length)
    | _ => throw (IO.userError "unsupported kind")
  let claimSourceAddr :=
    if includeStxStream then ⟨ByteArray.mk (Array.replicate 32 0)⟩
    else sourceAddr
  let claim : Ixon.ElabClaim := {
    kind
    seedPrelude
    sourceAddr := claimSourceAddr
    outputAddr
    importsAddr := none
    syntaxAddr := if withSyntax then some syntaxAddr else none
    exportsAddr := exportsAddr?
  }
  let claimBytes := claim.ser
  -- Verify Lean round-trip AND pure circuit parser agreement
  let dec ← IO.ofExcept (Ixon.ElabClaim.de claimBytes)
  if dec != claim then
    throw (IO.userError s!"{name}: ElabClaim round-trip mismatch")
  let parsed := parseElabClaim (byteListOfByteArray claimBytes)
  if !parsed.ok || parsed.sourceAddr != digestWordsOfAddress claimSourceAddr ||
     parsed.outputAddr != digestWordsOfAddress outputAddr then
    throw (IO.userError s!"{name}: circuit parseElabClaim mismatch")
  let claimAddr := claim.commit
  let args := addrTo8Words claimAddr
  let streams :=
    if includeStxStream then
      #[
        { channel := 0, key := args, values := bytesToNats claimBytes },
        { channel := 5, key := addrTo32Nats syntaxAddr, values := bytesToNats stxBytes }
      ]
    else
      #[
        { channel := 0, key := args, values := bytesToNats claimBytes },
        { channel := 4, key := addrTo32Nats sourceAddr, values := bytesToNats srcBytes }
      ]
  let inv : Ix.AiurInvocation.Invocation := {
    entry := entryName
    args := args
    streams := streams
  }
  let ixiBytes ← IO.ofExcept inv.encode
  let ixiPath := s!"{outDir}/{name}.ixi"
  IO.FS.writeBinFile ixiPath ixiBytes
  let argsCsv := String.intercalate "," (args.toList.map toString)
  IO.println s!"{name}: src={srcBytes.size}B stx={stxBytes.size}B consts={constCount} claim={claimBytes.size}B ixi={ixiBytes.size}B"
  IO.println s!"  claimAddr={claimAddr} sourceAddr={sourceAddr} outputAddr={outputAddr}"
  IO.println s!"  args={argsCsv}"

def main (args : List String) : IO Unit := do
  let outDir := args.headD "/tmp/ixfe-bench"
  IO.FS.createDirAll outDir
  writeFixture outDir "tiny-parse" "IxFrontend::verify_parse" tinySource .parseOnly false false false
  writeFixture outDir "pair-parse" "IxFrontend::verify_parse" frontendPairSource .parseOnly false false false
  writeFixture outDir "tiny-elab" "IxFrontend::verify_elab" tinySource .alphaEnv false false false
  writeFixture outDir "pair-elab" "IxFrontend::verify_elab" frontendPairSource .alphaEnv true false false
  writeFixture outDir "pair-full" "IxFrontend::verify_elab" frontendPairSource .alphaEnv true true true
  writeFixture outDir "tiny-elab-stx" "IxFrontend::verify_elab_stx" tinySource .alphaEnv false true false true
  writeFixture outDir "pair-elab-stx" "IxFrontend::verify_elab_stx" frontendPairSource .alphaEnv true true false true
  writeFixture outDir "pair-full-stx" "IxFrontend::verify_elab_stx" frontendPairSource .alphaEnv true true true true

end Ix.Frontend.Circuit.BenchGen

def main (args : List String) : IO Unit :=
  Ix.Frontend.Circuit.BenchGen.main args

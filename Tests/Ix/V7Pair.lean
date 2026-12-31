import Tests.Ix.V7Receipt
import Ix.Cli.FormalAiur
import Ix.Cli.PureStarkVerifierKernel

/-! Integration check for a real transparent VM leaf and its shape-0 wrapper.
The runner recomputes both public rows from the VM statement and the supplied
keys before calling the same backend as the CLI. The test keys are local
fixtures and this check makes no claim about their release provenance. -/

namespace Tests.Ix.V7Pair

open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims v7ClaimDigest64OfBytes)
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)

private def reject (label : String) (vk wire env : ByteArray) (expected : String) : IO Unit := do
  match v7Backend.verifyV7Envelope false vk wire env with
  | .ok _ => throw (IO.userError s!"{label} accepted modified claims")
  | .error why =>
    unless why == expected do throw (IO.userError s!"{label} unexpected rejection '{why}'")

private def checkEnvelope (label : String) (vk wire env : ByteArray) (width : Nat) : IO Unit := do
  unless wire.size == 16 + 8 * width do throw (IO.userError s!"{label} wrong serialized length")
  IO.ofExcept (v7Backend.verifyV7Envelope false vk wire env)
  let body := env.extract 141 env.size
  let some rows := decodeClaims wire | throw (IO.userError s!"{label} cannot decode claims")
  let [row] := rows.toList | throw (IO.userError s!"{label} expected one row")
  unless row.size == width && encodeClaims rows == wire && bodyClaims false body == some rows do
    throw (IO.userError s!"{label} expected the same canonical {width}-word row in the preamble")
  -- A stale digest would let a broken body comparison go unnoticed. Replace
  -- the claim digest, keeping the key, parameters and proof body unchanged.
  let changed (desc : String) (altered : ByteArray) : IO Unit := do
    if altered == wire then throw (IO.userError s!"{label} ineffective change {desc}")
    let digest ← IO.ofExcept (v7ClaimDigest64OfBytes altered)
    let framed := env.extract 0 77 ++ digest ++ body
    reject s!"{label} {desc}" vk altered framed
      "pure-Lean Protocol v7 STARK batch proof verification failed"
  for i in [:width] do
    let offset := 16 + 8 * i
    let altered := wire.set! offset (wire[offset]! ^^^ 1)
    reject s!"{label} word {i}" vk altered env "v7 envelope claim_digest_64 mismatch"
    changed s!"word {i}" altered
  changed "missing row" (encodeClaims #[])
  changed "extra row" (encodeClaims #[row, row])
  -- The row boundaries change while the flattened sequence stays the same.
  let split := encodeClaims #[row.extract 0 2, row.extract 2 width]
  if (v7Backend.verifyV7Envelope false vk split env).isOk then
    throw (IO.userError s!"{label} accepted split rows with the original header")
  changed "split row" split
  if width == 18 then
    changed "legacy VM row" (encodeClaims #[row.extract 0 10])
  else
    changed "legacy aggregation row" (encodeClaims #[row.extract 0 10 ++ row.extract 18 26])
    changed "swapped digests" (encodeClaims #[row.extract 0 2 ++ row.extract 18 34 ++ row.extract 2 18])
  IO.println s!"{label} accepted one {width}-word row and rejected every changed word and row"

def run (leafDir rootDir : System.FilePath) (leafIdx rootIdx : Nat) : IO Unit := do
  let leafVk ← IO.FS.readBinFile (leafDir / "vk")
  let rootVk ← IO.FS.readBinFile (rootDir / "vk")
  let statement ← IO.FS.readBinFile (leafDir / "statement")
  let claim ← IO.ofExcept (Ix.Claim.de statement)
  unless Ix.Claim.ser claim == statement do throw (IO.userError "noncanonical VM statement")
  let allowed := Aggr.allowedBlob leafVk leafIdx rootVk rootIdx
  unless allowed.size == 144 && allowed == (← IO.FS.readBinFile (rootDir / "allowed")) do
    throw (IO.userError "inconsistent allowed programs")
  let leaf := Ix.Cli.FormalAiur.ixvmClaimsBytes leafIdx claim
  let root := Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed rootIdx statement
  unless leaf == (← IO.FS.readBinFile (leafDir / "claims")) &&
      root == (← IO.FS.readBinFile (rootDir / "claims")) do
    throw (IO.userError "the proof generator and the host disagree on the public rows")
  let vmEnv ← IO.FS.readBinFile (leafDir / "envelope")
  let rootEnv ← IO.FS.readBinFile (rootDir / "envelope")
  checkEnvelope "VM" leafVk leaf vmEnv 18
  checkEnvelope "Wrapper" rootVk root rootEnv 34
  Tests.Ix.V7Receipt.check leafVk rootVk leafIdx rootIdx claim leaf root vmEnv rootEnv

end Tests.Ix.V7Pair

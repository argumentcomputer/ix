import Ix.Cli.FormalAiur
import Ix.Cli.PureStarkVerifierKernel

/-! Integration check for a real transparent VM leaf and its shape-0 wrapper.
The runner recomputes both public rows from the VM statement and the supplied
keys before calling the same backend as the CLI. The test keys are local
fixtures and this check makes no claim about their release provenance. -/

namespace Tests.Ix.V7Pair

open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)

private def checkEnvelope (label : String) (vk wire env : ByteArray)
    (width : Nat) (highWords : List Nat) : IO Unit := do
  unless wire.size == 16 + 8 * width do throw (IO.userError s!"{label} wrong serialized length")
  IO.ofExcept (v7Backend.verifyV7Envelope false vk wire env)
  let some rows := bodyClaims false (env.extract 141 env.size)
    | throw (IO.userError s!"{label} cannot read accepted batch")
  unless rows.size == 1 && rows[0]!.size == width do
    throw (IO.userError s!"{label} expected one {width}-word row")
  -- The changed bit is in the low 32 bits of a canonical field element.
  for i in highWords do
    let offset := 16 + 8 * i
    let changed := wire.set! offset (wire[offset]! ^^^ 1)
    if (v7Backend.verifyV7Envelope false vk changed env).isOk then
      throw (IO.userError s!"{label} accepted modified word {i}")
  IO.println s!"{label} accepted one {width}-word row and rejected {highWords.length} high-word changes"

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
  checkEnvelope "VM" leafVk leaf (← IO.FS.readBinFile (leafDir / "envelope")) 18 [10, 17]
  checkEnvelope "Wrapper" rootVk root (← IO.FS.readBinFile (rootDir / "envelope")) 34 [10, 17, 26, 33]

end Tests.Ix.V7Pair

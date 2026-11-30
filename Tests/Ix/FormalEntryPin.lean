import Ix.Cli.FormalAiur
import Ix.Cli.VerifyCmd
import IxCK.Kernel.Ixon.Prelude

/-! # IX-54: Entry-index pinning on direct `IXAIUR2` & `--binding-proof` paths

Unit and negative-control checks ensuring `Ix.Cli.FormalAiur.verify` enforces
`FormalKeys.checkEntry "ixvm"` (alongside `FormalKeys.check` and the call
namespace check) on BOTH:
1. the direct IxVM proof path (`ix verify <proof>`), and
2. the binding-proof path (`ix verify --binding-proof <binding> <proof>`),
failing closed before `verifyWrapper` is ever invoked whenever an artifact's
entry index for `"IxVM::verify_claim"` differs from `tools/formal-aiur.keys`. -/

namespace Tests.Ix.FormalEntryPin

open Ix.Cli Ix.Cli.FormalAiur

private def mentions (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def expectFail (label needle : String) (act : IO Unit) : IO Unit := do
  match ← act.toBaseIO with
  | .ok () => throw (IO.userError s!"formal-entry-pin: {label}: unexpectedly succeeded")
  | .error e =>
    let msg := toString e
    unless mentions msg needle do
      throw (IO.userError s!"formal-entry-pin: {label}: expected `{needle}`, got `{msg}`")

private def parseVerify (args : List String) : IO Cli.Parsed := do
  match verifyCmd.parse args with
  | .ok (_, parsed) => return parsed
  | .error _ => throw (IO.userError s!"formal-entry-pin: failed to parse verify args {args}")

def run : IO UInt32 := do
  try
    let pin ← FormalKeys.pinned "ixvm"
    let some pinnedEntry := pin.entry
      | throw (IO.userError "formal-entry-pin: tools/formal-aiur.keys pins no ixvm entry index")

    -- 1. Direct `FormalKeys.checkEntry` checks.
    FormalKeys.checkEntry "ixvm" pinnedEntry
    expectFail "checkEntry mismatched +1" "entry function index is not the pinned one"
      (FormalKeys.checkEntry "ixvm" (pinnedEntry + 1))
    expectFail "checkEntry mismatched +7" "entry function index is not the pinned one"
      (FormalKeys.checkEntry "ixvm" (pinnedEntry + 7))

    -- 2. Direct `checkPinnedIxvmIdentity` negative controls (entry index, channel, key).
    let dummyKey := "not-the-pinned-ixvm-key".toUTF8
    expectFail "identity mismatched entry index" "entry function index is not the pinned one"
      (checkPinnedIxvmIdentity dummyKey (pinnedEntry + 1) Aiur.functionChannel.n)
    expectFail "identity mismatched call namespace" "unexpected formal call namespace"
      (checkPinnedIxvmIdentity dummyKey pinnedEntry (Aiur.functionChannel.n + 1))
    expectFail "identity mismatched verifying key" "verifying key is not the pinned one"
      (checkPinnedIxvmIdentity dummyKey pinnedEntry Aiur.functionChannel.n)

    -- 3. End-to-end negative tests on BOTH direct `IXAIUR2` and `--binding-proof` paths of
    --    `FormalAiur.verifyWith`: mismatched entry index, wrong call channel, and wrong key
    --    must all fail closed (exit 1) BEFORE `verifyOne` (`verifyWrapper`) is ever called.
    let spec ← IO.ofExcept Ix.SpecDigest.specDigest
    let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
    let customTable := Address.blake3 "ix-54-custom-table".toUTF8
    let directClaim : Ix.Claim :=
      .check { spec, binding := defaultTable, axioms := none }
        (Address.blake3 "ix-54-direct-target".toUTF8) none
    let bindingClaim : Ix.Claim := .binding spec customTable
    let boundCheckClaim : Ix.Claim :=
      .check { spec, binding := customTable, axioms := none, bindingAssumed := true }
        (Address.blake3 "ix-54-bound-target".toUTF8) none

    let directWrapper : Ixon.Proof :=
      { claim := directClaim, proof := "IXAIUR2\x00ix-54-direct-negative-control".toUTF8 }
    let bindingWrapper : Ixon.Proof :=
      { claim := bindingClaim, proof := "IXAIUR2\x00ix-54-binding-negative-control".toUTF8 }
    let boundCheckWrapper : Ixon.Proof :=
      { claim := boundCheckClaim, proof := "IXAIUR2\x00ix-54-bound-check-negative-control".toUTF8 }

    let directAddr ← StoreIO.toIO (Store.write (Ixon.Proof.ser directWrapper))
    let boundCheckAddr ← StoreIO.toIO (Store.write (Ixon.Proof.ser boundCheckWrapper))
    let directStorePath ← StoreIO.toIO (Store.storePath directAddr)
    let boundCheckStorePath ← StoreIO.toIO (Store.storePath boundCheckAddr)

    try
      IO.FS.withTempDir fun dir => do
        let bindingFile := dir / "binding.ixon-proof"
        IO.FS.writeBinFile bindingFile (Ixon.Proof.ser bindingWrapper)

        let directParsed ← parseVerify [toString directAddr]
        let bindingParsed ← parseVerify ["--binding-proof", bindingFile.toString, toString boundCheckAddr]

        let cases : List (String × ByteArray × Nat × Nat) := [
          ("mismatched entry index (+1)", dummyKey, pinnedEntry + 1, Aiur.functionChannel.n),
          ("mismatched entry index (+42)", dummyKey, pinnedEntry + 42, Aiur.functionChannel.n),
          ("wrong call namespace", dummyKey, pinnedEntry, Aiur.functionChannel.n + 1),
          ("wrong verifying key", dummyKey, pinnedEntry, Aiur.functionChannel.n)]

        for (label, key, idx, chan) in cases do
          -- Direct IXAIUR2 path
          let directReached ← IO.mkRef false
          let rcDirect ← verifyWith directParsed
            (fun _ _ _ => throw (IO.userError "unexpected shrunk dispatch"))
            (fun _ => pure ((), key, idx, chan))
            (fun _ _ => do
              directReached.set true
              throw (IO.userError "verifyOne reached despite pin mismatch"))
          if ← directReached.get then
            throw (IO.userError s!"formal-entry-pin: direct path ({label}): verifyOne was invoked!")
          unless rcDirect == 1 do
            throw (IO.userError s!"formal-entry-pin: direct path ({label}): expected exit 1, got {rcDirect}")

          -- Binding-proof path
          let bindingReached ← IO.mkRef false
          let rcBinding ← verifyWith bindingParsed
            (fun _ _ _ => throw (IO.userError "unexpected shrunk dispatch"))
            (fun _ => pure ((), key, idx, chan))
            (fun _ _ => do
              bindingReached.set true
              throw (IO.userError "verifyOne reached despite pin mismatch"))
          if ← bindingReached.get then
            throw (IO.userError s!"formal-entry-pin: binding-proof path ({label}): verifyOne was invoked!")
          unless rcBinding == 1 do
            throw (IO.userError s!"formal-entry-pin: binding-proof path ({label}): expected exit 1, got {rcBinding}")
    finally
      if ← directStorePath.pathExists then IO.FS.removeFile directStorePath
      if ← boundCheckStorePath.pathExists then IO.FS.removeFile boundCheckStorePath

    IO.println s!"formal-entry-pin: passed (ixvm entry={pinnedEntry}, direct & binding-proof negative controls verified)"
    return 0
  catch e =>
    IO.eprintln s!"formal-entry-pin: {e}"
    return 1

end Tests.Ix.FormalEntryPin

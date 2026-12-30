import IxCC.Verifiers.CertiFriV7Verify

/-- Standalone CLI entrypoint for `verify-certifri-v7`. -/
def main (args : List String) : IO UInt32 := do
  let (requireZk, proofPath, claimPath) ← match args with
    | ["--zk", proof, claim] => pure (true, proof, claim)
    | [proof, claim] => pure (false, proof, claim)
    | _ =>
      IO.eprintln "usage: verify-certifri-v7 [--zk] <proof.bin> <claim64.bin>"
      return 1
  let proofBytes ← IO.FS.readBinFile proofPath
  let claimBytes ← IO.FS.readBinFile claimPath
  if claimBytes.size != 64 then
    IO.eprintln s!"verify-certifri-v7: expected 64-byte claim digest, got {claimBytes.size}"
    return 1
  match IxCC.Verifiers.CertiFriV7Verify.verifyV7ProofEnvelope proofBytes ⟨claimBytes⟩ none requireZk with
  | .ok _ => return 0
  | .error e =>
    IO.eprintln s!"verify-certifri-v7: {e}"
    return 1

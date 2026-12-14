import IxCCCorrect.Ep1Bridge.Shipped

/-! Print two of the four Route D pins of an EP1 build (`Scripts/VerifyEp1Elf.sh --derive-pins`):
the root of the binary environment and the BLAKE3 digest of the anonymous theorem closure, computed
by the functions `IxCC.Correct.Ep1Bridge.verifyClosures` compares them with. The script compiles
this file natively against the import closure of `IxCCCorrect.Ep1Bridge.Shipped`. -/

open IxCC

def main (args : List String) : IO UInt32 := do
  let [bin, thm] := args
    | IO.eprintln "usage: Ep1Pins BIN.ixe THM.ixe"
      return 2
  let binBytes ← IO.FS.readBinFile bin
  let thmBytes ← IO.FS.readBinFile thm
  match Ixon.V3.decodeAnonymousEnv binBytes with
  | .error e =>
    IO.eprintln s!"{bin}: {e}"
    return 1
  | .ok env =>
    IO.println s!"    env_root={env.root}"
    IO.println s!"    thm_digest={Ixon.Address.blake3Pure thmBytes}"
    return 0

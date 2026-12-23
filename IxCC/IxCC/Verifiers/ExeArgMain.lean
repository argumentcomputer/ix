import IxCC.Verifiers.ExeArgVerify

/-- Standalone CLI entrypoint for `verify-exe-arg`. -/
def main (args : List String) : IO UInt32 := do
  let rec parseFlags (zk : Bool) (allowHwFp : Bool) (pos : List String) :
      List String → Bool × Bool × List String
    | [] => (zk, allowHwFp, pos.reverse)
    | "--zk" :: xs => parseFlags true allowHwFp pos xs
    | "--no-hw-fp" :: xs => parseFlags zk false pos xs
    | x :: xs => parseFlags zk allowHwFp (x :: pos) xs
  let (requireZk, allowHwFp, positional) := parseFlags false true [] args
  match positional with
  | [bundlePath, claimPath] =>
    let bundle ← IO.FS.readBinFile bundlePath
    let claimBytes ← IO.FS.readBinFile claimPath
    if claimBytes.size != 64 then
      IO.eprintln s!"verify-exe-arg: expected 64-byte claim digest, got {claimBytes.size}"
      return 1
    let pol : IxCC.Verifiers.ExeArgVerify.ExeArgPolicy := { requireZk, allowHwFp }
    match IxCC.Verifiers.ExeArgVerify.verifyArgExeBundle bundle ⟨claimBytes⟩ pol with
    | .ok _ => return 0
    | .error e =>
      IO.eprintln s!"verify-exe-arg: {e}"
      return 1
  | _ =>
    IO.eprintln "usage: verify-exe-arg [--zk] [--no-hw-fp] <bundle.elf> <claim64.bin>"
    return 1

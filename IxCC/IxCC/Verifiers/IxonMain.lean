import IxCC.Verifiers.IxonVerify

/-- Standalone CLI entrypoint for `verify-ixon`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let bs ← IO.FS.readBinFile path
    match IxCC.Verifiers.IxonVerify.decodeHeaderV1 bs with
    | .ok _ => return 0
    | .error e =>
      IO.eprintln s!"verify-ixon: {e}"
      return 1
  | ["b2m16", path, digestPath] =>
    let bs ← IO.FS.readBinFile path
    let dig ← IO.FS.readBinFile digestPath
    if IxCC.Verifiers.IxonVerify.verifyB2M16Content bs ⟨dig⟩ then
      return 0
    else
      IO.eprintln "verify-ixon: B2M16 digest mismatch"
      return 1
  | _ =>
    IO.eprintln "usage: verify-ixon <object.bin> | verify-ixon b2m16 <object.bin> <digest64.bin>"
    return 1

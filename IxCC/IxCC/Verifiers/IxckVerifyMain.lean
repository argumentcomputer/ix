import IxCC.Verifiers.IxckVerifySelfHost

/-- Standalone CLI entrypoint for `verify-ixck-self-host`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [addrPath, bindingPath] =>
    let addrBytes ← IO.FS.readBinFile addrPath
    let bindingBytes ← IO.FS.readBinFile bindingPath
    if addrBytes.size != 64 then
      IO.eprintln s!"verify-ixck-self-host: expected 64-byte binding digest, got {addrBytes.size}"
      return 1
    match IxCC.Verifiers.IxckVerifySelfHost.verifyIxckBindingV1 ⟨addrBytes⟩ bindingBytes with
    | .ok _ => return 0
    | .error e =>
      IO.eprintln s!"verify-ixck-self-host: {e}"
      return 1
  | [addrPath, bindingPath, exePath] =>
    let addrBytes ← IO.FS.readBinFile addrPath
    let bindingBytes ← IO.FS.readBinFile bindingPath
    let exeBytes ← IO.FS.readBinFile exePath
    if addrBytes.size != 64 then
      IO.eprintln s!"verify-ixck-self-host: expected 64-byte binding digest, got {addrBytes.size}"
      return 1
    match IxCC.Verifiers.IxckVerifySelfHost.verifyIxckBindingV1 ⟨addrBytes⟩ bindingBytes with
    | .error e =>
      IO.eprintln s!"verify-ixck-self-host: {e}"
      return 1
    | .ok _ =>
      match IxCC.Verifiers.RecheckSelfHost.verifyRecheckImage exeBytes with
      | .ok _ => return 0
      | .error e =>
        IO.eprintln s!"verify-ixck-self-host: {e}"
        return 1
  | _ =>
    IO.eprintln "usage: verify-ixck-self-host <binding-addr64.bin> <binding.bin> [exe.elf]"
    return 1

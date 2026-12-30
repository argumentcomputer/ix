import IxCC.Verifiers.RecheckSelfHost

/-- Standalone CLI entrypoint for `verify-recheck-self-host`. -/
def main (args : List String) : IO UInt32 := do
  let (exePath, propPath?) ← match args with
    | [exe] => pure (exe, none)
    | [exe, "--prop", prop] => pure (exe, some prop)
    | _ =>
      IO.eprintln "usage: verify-recheck-self-host <exe.elf> [--prop <claim64.bin>]"
      return 1
  let image ← IO.FS.readBinFile exePath
  let expectedProp? ← match propPath? with
    | none => pure none
    | some p =>
      let bs ← IO.FS.readBinFile p
      if bs.size != 64 then
        IO.eprintln s!"verify-recheck-self-host: expected 64-byte claim digest, got {bs.size}"
        return 1
      pure (some ⟨bs⟩)
  match IxCC.Verifiers.RecheckSelfHost.verifyRecheckImage image expectedProp? with
  | .ok _ => return 0
  | .error e =>
    IO.eprintln s!"verify-recheck-self-host: {e}"
    return 1

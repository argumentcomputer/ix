import IxCCCorrect.Ep1Bridge.CellsShipped

/-! Independent consumer of the grounded stdin verifier. Run with `lake env lean --run`
in IxCC. Keep the proof library outside the production compiler's import closure.

Exit codes:
- `0`: ELF, ABI, pins, and theorem closure all verified.
- `2`: usage error.
- `3`: Route D rejected the artifact, pins, or theorem closure.
- `5`: `--closures-only` passed (partial check — no executable or ABI verified; intentionally non-zero). -/

open IxCC IxCC.Correct.Ep1Bridge IxCC.Correct.Ep1Bridge.Cells

private def pin (s : String) : IO Ixon.Address := do
  let some a := Ixon.Address.fromString s
    | throw (IO.userError "expected a 32-byte hexadecimal pin")
  return a

def main (args : List String) : IO UInt32 := do
  let [elf, bin, thm, target, env, digest, spec] := args
    | IO.eprintln "usage: VerifyRouteD.lean (ELF|--closures-only) BIN.ixe THM.ixe TARGET ENV THM_BLAKE3 THEOREM"
      return 2
  let pins : Pins := ⟨← pin target, ← pin env, ← pin digest, ← pin spec⟩
  let binBytes ← IO.FS.readBinFile bin
  let thmBytes ← IO.FS.readBinFile thm
  -- The anonymous EP1 theorem closure exceeds the binary reader's 16 MiB limit.
  let theoremLimits := { Src.KernelFront.defaultLimits with
    maxRecords := 65536, maxBlobs := 65536, maxTotalBytes := 128 * 1024 * 1024,
    maxRecordBytes := 8 * 1024 * 1024 }
  -- The EP1 binary closure with its `Nat` library also exceeds 16 MiB.
  let binaryLimits := { Src.KernelFront.defaultLimits with
    maxRecords := 65536, maxBlobs := 65536, maxTotalBytes := 64 * 1024 * 1024 }
  if elf == "--closures-only" then
    let some _ := verifyClosures pins binBytes thmBytes binaryLimits theoremLimits
      | IO.eprintln "Route D rejected the pins or theorem closure"
        return 3
    IO.println "Closures only. IxCK accepted the theorem environment and sub-reading passed."
    IO.println "No executable or ABI was checked (exiting 5; non-zero partial check)."
    IO.println s!"binary closure BLAKE3 {Ixon.Address.blake3Pure binBytes}"
    IO.println s!"target {pins.target} in environment {pins.env}"
    IO.println s!"theorem {pins.spec} in closure BLAKE3 {pins.theoremDigest}"
    return 5
  else
    let exeBytes ← IO.FS.readBinFile elf
    let some _ := IxCC.Correct.Ep1Bridge.Cells.verify pins exeBytes binBytes thmBytes none binaryLimits theoremLimits
      | IO.eprintln "Route D rejected the artifact, pins or theorem closure"
        return 3
    IO.println s!"ELF BLAKE3 {Ixon.Address.blake3Pure exeBytes}"
    IO.println "For every modeled exit 0 printing #1, the stored theorem's conclusion holds on stdin."
    IO.println s!"binary closure BLAKE3 {Ixon.Address.blake3Pure binBytes}"
    IO.println s!"target {pins.target} in environment {pins.env}"
    IO.println s!"theorem {pins.spec} in closure BLAKE3 {pins.theoremDigest}"
    return 0

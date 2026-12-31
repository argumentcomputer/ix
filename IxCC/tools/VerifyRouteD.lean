import IxCCCorrect.Ep1Bridge.CellsShipped

/-! Independent consumer of the grounded stdin verifier. Run with `lake env lean --run`
in IxCC. Keep the proof library outside the production compiler's import closure.

Each closure defaults to the decoder ceiling. Callers can lower the
binary and theorem budgets independently with `--max-total-bytes` and
`--max-theorem-bytes`. Neither option changes the per-record limits.

Exit codes:
- `0`: ELF, ABI, pins, and theorem closure all verified.
- `2`: usage error.
- `3`: Route D rejected the artifact, pins, or theorem closure.
- `5`: `--closures-only` passed (partial check — no executable or ABI verified; intentionally non-zero). -/

open IxCC IxCC.Correct.Ep1Bridge IxCC.Correct.Ep1Bridge.Cells

private def budget? (raw : String) : Option Nat := do
  guard (raw.length ≤ 9)
  let n ← raw.toNat?
  guard (0 < n ∧ n ≤ Recheck.maxDecodeTotalBytes)
  return n

private def budgets? : List String → Nat → Nat → Option (Nat × Nat × List String)
  | "--max-total-bytes" :: raw :: rest, _, t => do budgets? rest (← budget? raw) t
  | "--max-theorem-bytes" :: raw :: rest, b, _ => do budgets? rest b (← budget? raw)
  | ["--max-total-bytes"], _, _ | ["--max-theorem-bytes"], _, _ => none
  | rest, b, t => some (b, t, rest)

private def options? (args : List String) :=
  budgets? args Recheck.maxDecodeTotalBytes Recheck.maxDecodeTotalBytes

#guard options? ["--closures-only"] == some (268435456, 268435456, ["--closures-only"])
#guard options? ["--max-total-bytes", "167772160", "file"] == some (167772160, 268435456, ["file"])
#guard options? ["--max-theorem-bytes", "134217728", "--max-total-bytes", "67108864", "file"] ==
  some (67108864, 134217728, ["file"])
#guard (["0", "-1", "large", "268435457", "1000000000"]).all fun s =>
  (options? ["--max-total-bytes", s]).isNone && (options? ["--max-theorem-bytes", s]).isNone

private def pins? (target env digest spec : String) : Option Pins := do
  guard ([target, env, digest, spec].all fun s => s.length == 128)
  return ⟨← Ixon.Address.fromString target, ← Ixon.Address.fromString env,
    ← Ixon.Address.fromString digest, ← Ixon.Address.fromString spec⟩

def main (args : List String) : IO UInt32 := do
  let some (budget, theoremBudget, [elf, bin, thm, target, env, digest, spec]) := options? args
    | IO.eprintln "usage: VerifyRouteD.lean [--max-total-bytes N] [--max-theorem-bytes N] (ELF|--closures-only) BIN.ixe THM.ixe TARGET ENV THM_B2M16 THEOREM"
      return 2
  let some pins := pins? target env digest spec
    | IO.eprintln "expected four 64-byte hexadecimal pins"
      return 2
  -- Compact with the Nat library has 68,351 anonymous records in 206,168,520 bytes.
  -- Only the theorem needs more than 2^16 records. Keep both object limits.
  let theoremLimits := { Src.KernelFront.defaultLimits with
    maxRecords := 131072, maxBlobs := 65536, maxTotalBytes := theoremBudget,
    maxRecordBytes := 8 * 1024 * 1024 }
  -- The EP1 binary closure with its `Nat` library also exceeds 16 MiB.
  let binaryLimits := { Src.KernelFront.defaultLimits with
    maxRecords := 65536, maxBlobs := 65536, maxTotalBytes := budget }
  -- Reject oversized files before allocation. The byte checks still
  -- enforce both bounds on the actual data passed to the kernel.
  if (← (System.FilePath.mk bin).metadata).byteSize.toNat > budget ||
      (← (System.FilePath.mk thm).metadata).byteSize.toNat > theoremLimits.maxTotalBytes then
    IO.eprintln "Route D closure exceeds its byte budget"
    return 3
  let binBytes ← IO.FS.readBinFile bin
  let thmBytes ← IO.FS.readBinFile thm
  if binBytes.size > budget || thmBytes.size > theoremLimits.maxTotalBytes then
    IO.eprintln "Route D closure grew beyond its byte budget while reading"
    return 3
  if elf == "--closures-only" then
    let some _ := verifyClosures pins binBytes thmBytes binaryLimits theoremLimits
      | IO.eprintln "Route D rejected the pins or theorem closure"
        return 3
    IO.println "Closures only. IxCK accepted the theorem environment and sub-reading passed."
    IO.println "No executable or ABI was checked (exiting 5; non-zero partial check)."
    IO.println s!"binary closure B2M16 {Ixon.Address.b2m16Pure binBytes}"
    IO.println s!"target {pins.target} in environment {pins.env}"
    IO.println s!"theorem {pins.spec} in closure B2M16 {pins.theoremDigest}"
    return 5
  else
    let exeBytes ← IO.FS.readBinFile elf
    let some _ := IxCC.Correct.Ep1Bridge.Cells.verify pins exeBytes binBytes thmBytes none binaryLimits theoremLimits
      | IO.eprintln "Route D rejected the artifact, pins or theorem closure"
        return 3
    IO.println s!"ELF B2M16 {Ixon.Address.b2m16Pure exeBytes}"
    IO.println "For every modeled exit 0 printing #1, the stored theorem's conclusion holds on stdin."
    IO.println s!"binary closure B2M16 {Ixon.Address.b2m16Pure binBytes}"
    IO.println s!"target {pins.target} in environment {pins.env}"
    IO.println s!"theorem {pins.spec} in closure B2M16 {pins.theoremDigest}"
    return 0

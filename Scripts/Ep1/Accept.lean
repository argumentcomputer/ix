/-! # EP1 verifier ELF acceptance wrapper (`Scripts/Ep1/Accept.lean`)

Run a Route D-checked EP1 verifier ELF (`Scripts/VerifyEp1Elf.lean`) on one
frame and turn its verdict into an exit status: `0` when it accepts, `1` when
it rejects, `2` on a usage error.

The ELF itself exits `0` and prints `#0` when it rejects a frame. The theorem
Route D applies, `IxCC.Correct.Ep1Bridge.Cells.verify_sound` with
`verifyEp1*Pinned_sound_bits_124_ep1`, concerns the runs that exit `0` with
standard output exactly `#1` and a newline (`0x23 0x31 0x0a`), and nothing
else; this wrapper accepts exactly those runs. It passes no arguments to the
ELF, as the theorem requires.

Pure Lean 4 replacement for `Scripts/Ep1/accept.sh`.

Usage:
  `lean --run Scripts/Ep1/Accept.lean ELF FRAME`
  `lean --run Scripts/Ep1/Accept.lean --self-test`
-/

namespace Ep1Accept

open System (FilePath)

private def expectedStdout : ByteArray :=
  ByteArray.mk #[0x23, 0x31, 0x0a]

private def formatPreview (bs : ByteArray) : String := Id.run do
  let limit := min 64 bs.size
  let mut parts : Array String := #[]
  for i in [0:limit] do
    let b := bs[i]!
    let s :=
      if b == 0x0a then "\\n"
      else if b == 0x0d then "\\r"
      else if b == 0x09 then "\\t"
      else if b == 0x00 then "\\0"
      else if 0x20 ≤ b && b ≤ 0x7e then String.singleton (Char.ofNat b.toNat)
      else
        let hi := Nat.digitChar (b.toNat / 16)
        let lo := Nat.digitChar (b.toNat % 16)
        s!"\\x{hi}{lo}"
    parts := parts.push s
  return " ".intercalate parts.toList

private def checkAccepted (status : UInt32) (stdoutBytes : ByteArray) : Bool :=
  status == 0 && stdoutBytes == expectedStdout

private def selfTest : IO Unit := do
  unless checkAccepted 0 (ByteArray.mk #[0x23, 0x31, 0x0a]) do
    throw <| IO.userError "Ep1Accept self-test rejected valid #1\\n"
  if checkAccepted 0 (ByteArray.mk #[0x23, 0x30, 0x0a]) then
    throw <| IO.userError "Ep1Accept self-test accepted #0\\n"
  if checkAccepted 1 (ByteArray.mk #[0x23, 0x31, 0x0a]) then
    throw <| IO.userError "Ep1Accept self-test accepted nonzero exit code"
  if checkAccepted 0 (ByteArray.mk #[0x23, 0x31, 0x0a, 0x20]) then
    throw <| IO.userError "Ep1Accept self-test accepted trailing byte"

def run (elf frame : String) : IO UInt32 := do
  let checkPerms ← IO.Process.output { cmd := "test", args := #["-x", elf, "-a", "-r", frame] }
  unless checkPerms.exitCode == 0 do
    IO.eprintln "Scripts/Ep1/Accept.lean: need an executable ELF and a readable frame"
    return 2
  let frameBytes ← IO.FS.readBinFile (FilePath.mk frame)
  let child ← IO.Process.spawn {
    cmd := elf
    args := #[]
    stdin := .piped
    stdout := .piped
    stderr := .inherit
  }
  let (stdin, child) ← child.takeStdin
  let writeTask ← IO.asTask (do
    try
      stdin.write frameBytes
      stdin.flush
    catch _ => pure ())
  let stdoutTask ← IO.asTask child.stdout.readBinToEnd
  let _ ← IO.ofExcept writeTask.get
  let status ← child.wait
  let stdoutBytes ← IO.ofExcept stdoutTask.get
  if checkAccepted status stdoutBytes then
    IO.println s!"accepted: {elf} exited 0 and printed #1"
    return 0
  else
    IO.eprintln s!"rejected: {elf} exited {status} and printed {formatPreview stdoutBytes}"
    return 1

end Ep1Accept

def main (args : List String) : IO UInt32 := do
  Ep1Accept.selfTest
  match args with
  | ["--self-test"] =>
    IO.println "[ep1-accept] self-test passed."
    return 0
  | [elf, frame] => Ep1Accept.run elf frame
  | _ =>
    IO.eprintln "usage: Scripts/Ep1/Accept.lean ELF FRAME"
    return 2

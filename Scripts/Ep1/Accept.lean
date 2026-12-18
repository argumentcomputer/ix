/-! # EP1 verifier ELF acceptance wrapper (`Scripts/Ep1/Accept.lean`)

Run a Route D-checked EP1 verifier ELF (`Scripts/VerifyEp1Elf.lean`) on one
frame and turn its verdict into an exit status: `0` when it accepts (the full
frame was written and flushed to stdin without error, and the ELF exited `0`
with stdout exactly `#1\n`), `1` when it rejects, stdin write/flush fails, or
the child process cannot be executed or collected, and `2` on a usage error or
a missing, non-regular, or unreadable input file.

The ELF itself exits `0` and prints `#0` when it rejects a frame. The theorem
Route D applies, `IxCC.Correct.Ep1Bridge.verify_sound` with
`verifyEp1*Pinned_sound_bits_124_ep1`, concerns the runs that exit `0` with
standard output exactly `#1` and a newline (`0x23 0x31 0x0a`), and nothing
else; this wrapper accepts only those runs when the entire frame is delivered
to stdin cleanly. It passes no arguments to the ELF, as the theorem requires.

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

private def checkAccepted (writeOk : Bool) (status : UInt32) (stdoutBytes : ByteArray) : Bool :=
  writeOk && status == 0 && stdoutBytes == expectedStdout

private def selfTest : IO Unit := do
  unless checkAccepted true 0 (ByteArray.mk #[0x23, 0x31, 0x0a]) do
    throw <| IO.userError "Ep1Accept self-test rejected valid #1\\n"
  if checkAccepted false 0 (ByteArray.mk #[0x23, 0x31, 0x0a]) then
    throw <| IO.userError "Ep1Accept self-test accepted after stdin write failure"
  if checkAccepted true 0 (ByteArray.mk #[0x23, 0x30, 0x0a]) then
    throw <| IO.userError "Ep1Accept self-test accepted #0\\n"
  if checkAccepted true 1 (ByteArray.mk #[0x23, 0x31, 0x0a]) then
    throw <| IO.userError "Ep1Accept self-test accepted nonzero exit code"
  if checkAccepted true 0 (ByteArray.mk #[0x23, 0x31, 0x0a, 0x20]) then
    throw <| IO.userError "Ep1Accept self-test accepted trailing byte"
  if checkAccepted true 0 (ByteArray.mk #[0x23, 0x31]) then
    throw <| IO.userError "Ep1Accept self-test accepted #1 without newline"
  if checkAccepted true 0 ByteArray.empty then
    throw <| IO.userError "Ep1Accept self-test accepted empty stdout"

private def resolveRegularFile (role path : String) : IO (Except String FilePath) := do
  let fp := FilePath.mk path
  let md ← match ← fp.metadata.toBaseIO with
    | .ok m => pure m
    | .error e => return .error s!"{role} '{path}' cannot be accessed: {e}"
  if md.type != .file then
    return .error s!"{role} '{path}' must be a regular file"
  match ← (IO.FS.realPath fp).toBaseIO with
  | .ok resolved => return .ok resolved
  | .error e => return .error s!"{role} '{path}' cannot be resolved: {e}"

private def startStdinWriter
    (child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit })
    (frameBytes : ByteArray) :
    IO (Task (Except IO.Error Unit) ×
      IO.Process.Child { stdin := .null, stdout := .piped, stderr := .inherit }) := do
  let (stdin, child) ← child.takeStdin
  let writeTask ← IO.asTask (prio := .dedicated) do
    stdin.write frameBytes
    stdin.flush
  return (writeTask, child)

private def awaitTask (t : Task (Except IO.Error α)) : BaseIO (Except IO.Error α) :=
  pure t.get

def run (elf frame : String) : IO UInt32 := do
  -- `IO.FS.Metadata` does not expose POSIX execute-mode bits; check existence and
  -- regular-file type natively (without `PATH` lookup or a shell) and resolve to
  -- an absolute path so `spawn` cannot resolve `elf` via `PATH`. Non-executable
  -- binaries then fail closed at `execve` inside `IO.Process.spawn`.
  let elfReal ← match ← resolveRegularFile "ELF" elf with
    | .ok p => pure p
    | .error msg =>
      IO.eprintln s!"Scripts/Ep1/Accept.lean: {msg}"
      return 2
  let frameReal ← match ← resolveRegularFile "frame" frame with
    | .ok p => pure p
    | .error msg =>
      IO.eprintln s!"Scripts/Ep1/Accept.lean: {msg}"
      return 2
  let frameBytes ← match ← (IO.FS.readBinFile frameReal).toBaseIO with
    | .ok bs => pure bs
    | .error e =>
      IO.eprintln s!"Scripts/Ep1/Accept.lean: frame '{frame}' cannot be read: {e}"
      return 2
  let child ← match ← (IO.Process.spawn {
    cmd := elfReal.toString
    args := #[]
    stdin := .piped
    stdout := .piped
    stderr := .inherit
  }).toBaseIO with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"Scripts/Ep1/Accept.lean: failed to spawn '{elf}': {e}"
      return 1
  let (writeTask, child) ← startStdinWriter child frameBytes
  let stdoutTask ← IO.asTask (prio := .dedicated) child.stdout.readBinToEnd
  -- Wait for and drop the writer task first so its `stdin` handle closes cleanly
  -- (delivering EOF or releasing the pipe after EPIPE), while always reaping the
  -- child and draining stdout even when writing/flushing stdin failed.
  let writeRes : Except IO.Error Unit ← awaitTask writeTask
  let statusRes : Except IO.Error UInt32 ← child.wait.toBaseIO
  let stdoutRes : Except IO.Error ByteArray ← awaitTask stdoutTask
  match writeRes with
  | .error e =>
    IO.eprintln s!"rejected: failed to write/flush frame to {elf} stdin: {e}"
  | .ok () => pure ()
  match statusRes, stdoutRes with
  | .error we, .error se =>
    IO.eprintln s!"rejected: failed to wait for {elf}: {we}; failed to read stdout: {se}"
    return 1
  | .error we, .ok stdoutBytes =>
    IO.eprintln s!"rejected: failed to wait for {elf}: {we} (stdout: {formatPreview stdoutBytes})"
    return 1
  | .ok status, .error se =>
    IO.eprintln s!"rejected: {elf} exited {status}, but failed to read stdout: {se}"
    return 1
  | .ok status, .ok stdoutBytes =>
    let writeOk := match writeRes with | .ok () => true | .error _ => false
    if checkAccepted writeOk status stdoutBytes then
      IO.println s!"accepted: {elf} exited 0 and printed #1"
      return 0
    else if checkAccepted true status stdoutBytes then
      IO.eprintln s!"rejected: {elf} exited 0 and printed #1, but refusing to accept after stdin write/flush failure"
      return 1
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

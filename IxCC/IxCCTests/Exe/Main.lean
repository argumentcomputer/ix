import IxCCTests.Exe.Machine
import IxCCTests.Exe.FoldGuard
import IxCCTests.Exe.Cert
import IxCCTests.Exe.WordRoots
import IxCCTests.Exe.RodataStream
import IxCCTests.Sys.Suite

/-! Thin root of the `tests-exe` executable: the suite's parts, then the
numeric state machines', the fold guard's (`fixtures/fold`), the hardened
`.ix.cert` v1 + `verify-exe` + `KF-4`/`FE-4` controls, roots with word
parameters end to end, the `.rodata` + streaming `ByteArray` shell, and the
P3 `IxCC.Sys.Prog` + `CallSpec` suite.
`--session-lines` prints the oracle driver's input for the long sessions
(`IxCCTests.Exe.MachineSessions`); `--fold-root ROOT [EXE]` is the fold guard
part's child process (`IxCCTests.Exe.FoldGuard.child`). -/

def main (args : List String) : IO UInt32 := do
  if args == ["--session-lines"] then
    for line in IxCCTests.Exe.MachineSessions.oracleLines do IO.println line
    return 0
  match args with
  | ["--fold-root", root] => IxCCTests.Exe.FoldGuard.child root none
  | ["--fold-root", root, exe] => IxCCTests.Exe.FoldGuard.child root (some exe)
  | _ =>
    IxCCTests.Exe.Suite.mainWith [("numeric state machines", IxCCTests.Exe.Machine.part),
      ("fold guard (fixtures/fold)", IxCCTests.Exe.FoldGuard.part),
      ("hardened .ix.cert v1 & KF-4/FE-4", IxCCTests.Exe.Cert.part),
      ("roots with word parameters, end to end", IxCCTests.Exe.WordRoots.part),
      (".rodata PF_R & streaming ByteArray shell", IxCCTests.Exe.RodataStream.part),
      ("P3 IxCC.Sys.Prog & CallSpec P0 syscalls", IxCCTests.Sys.Suite.part)] args

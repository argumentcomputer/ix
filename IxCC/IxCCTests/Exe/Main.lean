import IxCCTests.Exe.FoldGuard
import IxCCTests.Exe.WordRoots
import IxCCTests.Exe.RodataStream
import IxCCTests.Sys.Suite

/-! Thin root of the `tests-exe` executable: the suite's parts, then the
fold guard's (`fixtures/fold`), roots with word parameters end to end,
the `.rodata` + streaming `ByteArray` shell, and the P3 `IxCC.Sys.Prog` + `CallSpec` suite.
`--fold-root ROOT [EXE]` is the fold guard part's child process (`IxCCTests.Exe.FoldGuard.child`). -/

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--fold-root", root] => IxCCTests.Exe.FoldGuard.child root none
  | ["--fold-root", root, exe] => IxCCTests.Exe.FoldGuard.child root (some exe)
  | _ =>
    IxCCTests.Exe.Suite.mainWith [
      ("fold guard (fixtures/fold)", IxCCTests.Exe.FoldGuard.part),
      ("roots with word parameters, end to end", IxCCTests.Exe.WordRoots.part),
      (".rodata PF_R & streaming ByteArray shell", IxCCTests.Exe.RodataStream.part),
      ("P3 IxCC.Sys.Prog & CallSpec P0 syscalls", IxCCTests.Sys.Suite.part)] args

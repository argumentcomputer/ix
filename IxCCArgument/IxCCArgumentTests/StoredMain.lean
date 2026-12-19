import IxCCArgumentTests.Corpus

/-! The executable `argument-stored`: `IxCC.Argument.Tests.storedRun` (how far IxCK's reading is
from the reader's declarations in `IxVM.Consistency.StoredAs`'s sense, over every committed
closure; evidence for `plans/BRIDGE-V3.md`). Run from the repository root:
`lake -d IxCCArgument exe argument-stored`. -/

def main : IO UInt32 := IxCC.Argument.Tests.storedRun

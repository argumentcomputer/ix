import IxCCArgumentTests.Corpus

/-! The executable `argument-corpus`: `IxCC.Argument.Tests.corpusRun` (the census and lemma B's
data hypotheses over every committed closure). Run from the repository root:
`lake -d IxCCArgument exe argument-corpus`. -/

def main : IO UInt32 := IxCC.Argument.Tests.corpusRun

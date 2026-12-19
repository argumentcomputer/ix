import IxCCArgumentTests.AlignedCorpus

/-! The executable `argument-aligned`: `IxCC.Argument.Tests.alignedCorpusRun` (Bridge V3 corpus
measurement across all 63 committed `.ixe` closures and all committed corpus roots: `readAligned`
acceptance, `c.binders` `pw` agreement, `sumRules` / `compareParams` comparison, and `groundCheck`
on `readAligned` vs `readEnv`). Run from the repository root:
`lake -d IxCCArgument exe argument-aligned`. -/

def main : IO UInt32 := IxCC.Argument.Tests.alignedCorpusRun

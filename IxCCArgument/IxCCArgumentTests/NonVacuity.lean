import IxCCArgumentTests.Corpus

/-!
# Lemma B is not vacuous on a committed closure (`IxCCArgumentTests.NonVacuity`)

`IxCC.Argument.Tests.nonVacuity` (`IxCCArgumentTests.Corpus`) on `fib`, at elaboration: the build
fails on a mismatch. The whole corpus is the executable `argument-corpus`.

Run: `lake -d IxCCArgument build IxCCArgumentTests`.
-/

#eval IxCC.Argument.Tests.nonVacuity "IxCC/fixtures/ixon-v4/bench-k1/fib.ixe"

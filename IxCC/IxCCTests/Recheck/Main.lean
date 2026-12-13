import IxCCTests.Recheck.Run
import IxCCTests.Own.Plain.ContractTests

/-! Thin root of the `tests-recheck` executable. `raw-gate-census` prints the runtime procedures
the raw programs of the positive `@[no_rc]` fixtures reach, and whether each is admitted. -/

def main (args : List String) : IO UInt32 :=
  match args with
  | ["raw-gate-census"] => do
    IxCCTests.Own.Plain.ContractTests.printRawGateCensus
    pure 0
  | _ => IxCCTests.Recheck.Run.main args

import IxCCTests.IxMP.Harness

/-! The IxMP harness's executable (`tests-ixmp`); the logic is in `IxCCTests.IxMP.Harness`. -/

def main (args : List String) : IO UInt32 := IxCCTests.IxMP.main args

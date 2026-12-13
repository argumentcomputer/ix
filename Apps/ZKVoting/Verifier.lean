/-- The voting example has no verifier yet. Never signal verification success. -/
def main (_args : List String) : IO UInt32 := do
  IO.eprintln "ZKVoting verification is not implemented"
  return 1

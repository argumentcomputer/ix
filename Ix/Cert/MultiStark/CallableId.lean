import Ix.Cert.MultiStark.KeyOfPlan

/-! # Callable numbering shared by the certificate builders -/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur.Execution

/-- The callable numbering a certificate groups by: positions among the callables of `bc`,
failing for an unknown name. -/
def buildIdOf (bc : Bytecode Fp) (name : String) : Except String Nat :=
  if (callableNamesOf bc).contains name then pure ((callableNamesOf bc).idxOf name)
  else throw s!"unknown grouped callable {name}"

theorem buildIdOf_ok {bc : Bytecode Fp} {x : String} {n : Nat}
    (h : buildIdOf bc x = .ok n) : n = callableIndexOf bc x := by
  unfold buildIdOf at h
  split at h
  · cases h; rfl
  · cases h

end Ix.Cert.MultiStark.FormalKey

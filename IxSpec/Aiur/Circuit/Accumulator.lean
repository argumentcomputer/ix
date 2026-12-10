import Aiur.Algebra

namespace Aiur.Circuit

/-- A finite ledger of signed changes. Its value is the sum at each claim,
not the length of the ledger. Negative intermediate balances are permitted. -/
abbrev Accumulator (α : Type) := List (α × Int)

namespace Accumulator

def value [DecidableEq α] (entries : Accumulator α) (claim : α) : Int :=
  (entries.map fun entry => if entry.1 = claim then entry.2 else 0).sum

def isZero [DecidableEq α] (entries : Accumulator α) : Bool :=
  entries.all fun entry => decide (value entries entry.1 = 0)

/-- Add one occurrence of each requirement. -/
def requires (claims : List α) : Accumulator α := claims.map (fun claim => (claim, 1))

/-- A provide subtracts its integer weight; requirements are never scaled. -/
def provides (claims : List (α × Int)) : Accumulator α := claims.map (fun entry => (entry.1, -entry.2))

end Accumulator
end Aiur.Circuit

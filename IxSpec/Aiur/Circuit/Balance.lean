import Aiur.Circuit.Accumulator

namespace Aiur.Circuit

/-- A rule's conclusion and its active premise occurrences. -/
abbrev RuleClaims (α : Type) := α × List α

namespace Balance

def required (static : α → Bool) (root : α) (rules : List (RuleClaims α)) : List α :=
  (root :: rules.flatMap Prod.snd).filter (fun claim => !static claim)

def accumulator (static : α → Bool) (root : α) (rules : List (RuleClaims α × Int)) : Accumulator α :=
  Accumulator.requires (required static root (rules.map Prod.fst)) ++
    Accumulator.provides (rules.map fun rule => (rule.1.1, rule.2))

/-- Allocate all demand for a conclusion to its first providing row. Repeated
providers get weight zero, while their premises remain ordinary requirements. -/
def weigh [DecidableEq α] (demands : List α) : List (RuleClaims α) → List (RuleClaims α × Int)
  | [] => []
  | rule :: rules => (rule, (demands.count rule.1 : Int)) ::
      weigh (demands.filter (fun claim => decide (claim ≠ rule.1))) rules

end Balance
end Aiur.Circuit

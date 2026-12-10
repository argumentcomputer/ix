import Aiur.Algebra
import Aiur.AST

namespace Aiur.Library.Carry

/-- The shared input domain and its low digit. Keeping one row generator
ensures the two precommitted traces use exactly the same ordering. -/
def rows (base count : Nat) : List (Nat × Nat) :=
  (List.range count).map fun n => (n, n % base)

/-- The original two-output relation, after conversion to the chosen field. -/
def fullRows (F : Type) [NatCast F] (base count : Nat) : List (F × F × F) :=
  (List.range count).map fun (n : Nat) =>
    ((n : F), ((n % base : Nat) : F), ((n / base : Nat) : F))

/-- The slimmer relation used by the actual generated tables. -/
def fieldRows (F : Type) [NatCast F] (base count : Nat) : List (F × F) :=
  (rows base count).map fun (n, byte) => ((n : F), (byte : F))

variable {F : Type} [Field F]

end Aiur.Library.Carry

import Aiur.Algebra
import Aiur.Library.U32

/-! Explicit field selection for the IxVM word implementation. -/
namespace Aiur.Library.U32.Goldilocks

abbrev modulus := 18446744069414584321
abbrev F := ZMod modulus

theorem modulus_prime : Nat.Prime modulus := sorry

instance : Fact (Nat.Prime modulus) := ⟨modulus_prime⟩

theorem compatible : U32.Compatible F := U32.compatible_of_charP F modulus (by decide)

def program : Modules.Program F := U32.program F compatible

end Aiur.Library.U32.Goldilocks

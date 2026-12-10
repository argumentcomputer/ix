import Aiur.Runtime

namespace Aiur

/-- Environments contain values with valid constructor payloads. -/
def Environment.WellFormed (decls : Declarations) (locals : Environment F A) : Prop :=
  ∀ binding ∈ locals, binding.2.wellFormed decls = true

end Aiur

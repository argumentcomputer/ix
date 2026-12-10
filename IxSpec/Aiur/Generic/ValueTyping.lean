import Aiur.Generic.Runtime
import Aiur.ValueFormed

namespace Aiur.Generic

/-- The declarations needed to validate an actual value. Pointer targets are
opaque here; the typechecker separately validates their names and layouts. -/
def knownType (decls : Declarations) : Aiur.Ty → Bool
  | .field | .ptr _ => true
  | .tuple ts => (ts.map (knownType decls)).all id
  | .enum n => (decls.findEnum? n).isSome
termination_by t => sizeOf t

def closedEnums (decls : Declarations) : Prop :=
  ∀ d ∈ decls, ∀ c ∈ d.constructors, ∀ t ∈ c.fields, knownType decls t = true

instance (decls : Declarations) : Decidable (closedEnums decls) :=
  inferInstanceAs (Decidable (∀ d ∈ decls, ∀ c ∈ d.constructors, ∀ t ∈ c.fields, knownType decls t = true))

end Aiur.Generic

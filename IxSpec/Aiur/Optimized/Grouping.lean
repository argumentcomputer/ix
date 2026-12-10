import Aiur.Optimized.Activation

/-! Function grouping preserves logical call identities. Members share data
columns, while columns needed to silence cubic constraints and lookup enables
are private. A quadratic constraint may acquire a member selector; a cubic
constraint is retained only after checking that private zeroes silence it.
The construction does not assume a field characteristic or a group-size bound.
-/
namespace Aiur.Optimized.Grouping

open Circuit
variable {F : Type} [Field F] [DecidableEq F]

def erase (privateCols : List Nat) (p : Polynomial F) : Polynomial F :=
  (p.subst fun v => if privateCols.contains v then .const 0 else .var v).simplify

def silent (privateCols : List Nat) (p : Polynomial F) : Bool :=
  erase privateCols p == .const 0

def gate (selector : Nat) (privateCols : List Nat) (p : Polynomial F) : Polynomial F :=
  if silent privateCols p then p else .mul (.var selector) p

def privateZero (selector column : Nat) : Polynomial F :=
  .mul (.sub (.const 1) (.var selector)) (.var column)

def member (source : Chip F) (selector : Nat) (privateCols : List Nat) : Chip F :=
  { source with constraints := source.constraints.map (gate selector privateCols) ++
      privateCols.map (privateZero selector) }

/-- Prefix exclusion is linear in the group size and sound in every field,
including characteristic two. No unchecked cast of the group size is used. -/
def Exclusive : List F → Prop
  | [] => True
  | s :: ss => (s = 0 ∨ s = 1) ∧ s * ss.sum = 0 ∧ Exclusive ss

end Aiur.Optimized.Grouping

import Aiur.Optimized.Grouping.Payload

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

def restrict (width v : Nat) : Polynomial F :=
  if v < width then .var v else .const 0

/-- Truncating the assignment to the actual exported row width must preserve
every equation and decoded payload. This prevents completeness from relying
on an infinite assignment with values outside the allocated columns. -/
def Layout.FiniteCertificate (g : Layout F) : Prop :=
  (∀ p ∈ g.constraints, (p.subst (restrict g.width)).Identical p) ∧
  (g.activation.subst (restrict g.width)).Identical g.activation ∧
  ∀ m ∈ g.members, m.selector < g.width ∧
    ((g.view m).subst (restrict g.width)).Identical (g.view m)

private def wireValueInBounds (width : Nat) (v : WireValue (Polynomial F)) : Bool :=
  v.words.all (·.inBounds width)

private def messageInBounds (width : Nat) (m : Message (Polynomial F)) : Bool :=
  m.args.all (wireValueInBounds width) && wireValueInBounds width m.result

private def payloadInBounds (width : Nat) (p : Payload (Polynomial F)) : Bool :=
  messageInBounds width p.root &&
  p.calls.all (fun (e, m) => e.inBounds width && messageInBounds width m) &&
  p.cells.all (fun (e, a, v) => e.inBounds width && a.inBounds width && wireValueInBounds width v)

instance (g : Layout F) : Decidable g.FiniteCertificate := sorry

/-- The physical rule uses a finite row with exactly the exported width. -/
def Layout.RowRule (g : Layout F) (rom : WireROM F) (root : Message F)
    (premises : List (Message F)) : Prop :=
  ∃ (row : Row F) (m : Member F), row.chip = g.name ∧ row.values.length = g.width ∧ m ∈ g.members ∧
    g.ValidRow rom row.assignment ∧ row.assignment m.selector = 1 ∧
    ((g.view m).denote row.assignment).root = root ∧
    ((g.view m).denote row.assignment).requirements = premises

end Aiur.Optimized.Grouping

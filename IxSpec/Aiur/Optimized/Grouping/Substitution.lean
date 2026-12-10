import Aiur.Optimized.Grouping.Selection

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

def replacement (bindings : List (Nat × Polynomial F)) (v : Nat) : Polynomial F :=
  ((bindings.find? (fun b => b.1 == v)).map Prod.snd).getD (.var v)

def Layout.baseBindings (g : Layout F) (mode : Option Nat) : List (Nat × Polynomial F) :=
  g.members.flatMap fun m =>
    (m.selector, .const (selected mode m)) ::
      if mode = some m.selector then [] else
        m.privateCols.map fun v => (m.columns[v]?.getD 0, .const 0)

def Layout.base (g : Layout F) (mode : Option Nat) := replacement (g.baseBindings mode)

def Layout.backBindings (g : Layout F) (mode : Option Nat) : List (Nat × Polynomial F) :=
  let base := g.base mode
  g.members.flatMap fun m => m.writes.map fun (column, value) =>
    (column, if mode = some m.selector then value.subst base else .const 0)

def Layout.back (g : Layout F) (mode : Option Nat) : Nat → Polynomial F :=
  replacement (g.backBindings mode ++ g.baseBindings mode)

/-- A concrete extension of a source row: source columns, activation, then
private lifted arguments. The certificate checks this proposed extension;
no property of the placement heuristic is assumed. -/
def Member.embeddingBase (m : Member F) : Nat → Polynomial F :=
  replacement (((List.range m.origin.numVars).map fun v => (m.columns[v]?.getD 0, .var v)) ++
    [(m.selector, .const 1)])

def Member.embedding (m : Member F) : Nat → Polynomial F :=
  let columns := m.columns.toList
  let original := m.embeddingBase
  let base := fun column => if columns.contains column then original column else .const 0
  let writes := m.writes.map fun (column, value) => (column, value.subst base)
  fun v => match writes.find? (fun w => w.1 == v) with
    | some w => w.2
    | none => base v

end Aiur.Optimized.Grouping

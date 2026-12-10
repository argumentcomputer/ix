import Aiur.Optimized.EndToEnd
import Aiur.Circuit.Balance
import Aiur.Circuit.Basic

/-!
# The memo checker over grouped, activated circuits

`Circuit.System.checkMemo` checks rows of the ungrouped circuits. The prover
commits to the grouped, activated circuits of a `Grouping.Plan`: every
ungrouped chip gains a row-activation selector (`Activation.compile`), and
grouped chips share columns behind member selectors (`Grouping.Layout`).
`Plan.checkMemo` checks exactly those rows:

* a row names its physical circuit;
* an ungrouped row must satisfy the activated chip; with selector `1` it
  provides the chip's conclusion and demands its enabled premises;
* a grouped row must have the layout's width and satisfy its constraints; with
  activation `1` the selected member's view supplies the conclusion and
  premises, and the row must be valid (`Layout.ValidRow`, including memory);
* a row whose selector or activation is `0` is padding: it contributes no
  message and must have weight `0`, as `(1 - activation) · m = 0` forces;
* provide weights are arbitrary integers and premises have weight one, as in
  `System.checkMemo`.

`Plan.checkMemo_graph` turns acceptance into a memo graph over the source system
with at most one row node per row. Padding silence (`Activation.zero_requirements`,
`Checked.padding_sound`) is what makes ignoring padding rows faithful to the
deployed circuits; soundness does not need it.
-/

namespace Aiur.Optimized.Grouping

open Circuit

variable {F : Type} [Field F] [DecidableEq F]

instance (constraints : List (Polynomial F)) (a : Nat → F) :
    Decidable (Satisfies constraints a) := by
  unfold Satisfies Scalar.Circuit.Satisfies
  infer_instance

instance (g : Layout F) (rom : WireROM F) (a : Nat → F) : Decidable (g.ValidRow rom a) :=
  decidable_of_iff (Satisfies g.constraints a ∧ g.activation.denote a = 1 ∧
      ∀ m ∈ g.members, a m.selector = 1 → ∀ cell ∈ ((g.view m).denote a).cells, cell.1 = 1 →
        ∃ entry ∈ rom.entries, entry = (cell.2.1, cell.2.2)) (by
    simp only [Layout.ValidRow, Payload.MemoryValid, exists_eq_right])

/-- A grouped row: padding (`none`) when its activation is `0`, otherwise the
selected member's conclusion and premises. -/
def Layout.inspectRow (g : Layout F) (rom : WireROM F) (row : Row F) :
    Except String (Option (RuleClaims (Message F))) :=
  if row.values.length = g.width ∧ Satisfies g.constraints row.assignment then
    if g.activation.denote row.assignment = 0 then .ok none
    else
      match g.members.find? (fun m => decide (row.assignment m.selector = 1)) with
      | none => .error s!"group {g.name}: no selected member"
      | some m =>
          if g.ValidRow rom row.assignment then
            .ok (some (((g.view m).denote row.assignment).root,
              ((g.view m).denote row.assignment).requirements))
          else .error s!"group {g.name}: invalid active row"
  else .error s!"group {g.name}: wrong width or failed constraint"

/-- The weighted rules of the active rows. -/
def activeRules (weighed : List (Option α)) : List α := weighed.filterMap fun result => result

variable {source : Circuit.System F} {id : String → Except String Nat}

/-- A physical row of a plan, named by its circuit. -/
def Plan.inspectRow (plan : Plan source id) (rom : WireROM F) (row : Row F) :
    Except String (Option (RuleClaims (Message F))) :=
  match plan.singles.find? (·.name == row.chip) with
  | some chip =>
      match (Activation.compile chip).checkRow rom row with
      | .error error => .error (reprStr error)
      | .ok claims => .ok (if row.assignment chip.numVars = 1 then some claims else none)
  | none =>
      match plan.groups.find? (·.checked.layout.name == row.chip) with
      | some packed => packed.checked.layout.inspectRow rom row
      | none => .error s!"unknown physical circuit {row.chip}"

/-- A weighted row: padding must not provide. -/
def Plan.weigh (plan : Plan source id) (rom : WireROM F) (weighted : WeightedRow F) :
    Except String (Option (RuleClaims (Message F) × Int)) :=
  match plan.inspectRow rom weighted.row with
  | .error error => .error error
  | .ok none => if weighted.multiplicity = 0 then .ok none else .error "a padding row provides a claim"
  | .ok (some claims) => .ok (some (claims, weighted.multiplicity))

/-- The LogUp-style abstraction of the deployed grouped, activated circuits:
integer provide weights on active rows, unit premises, silent padding. -/
def Plan.checkMemo (plan : Plan source id) (rom : WireROM F) (root : Message F)
    (rows : List (WeightedRow F)) : Except String Unit :=
  match source.checkContext rom root with
  | .error error => .error (reprStr error)
  | .ok () =>
      match rows.mapM (plan.weigh rom) with
      | .error error => .error error
      | .ok weighed =>
          if (Balance.accumulator (fun c => decide (source.MapClaim c)) root
              (activeRules weighed)).isZero then .ok ()
          else .error "unbalanced lookup messages"

end Aiur.Optimized.Grouping

import Aiur.Optimized.Grouping.Packets
import Aiur.Optimized.Physical

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]
variable {id : String → Except String Nat}

structure Packed (F : Type) [Field F] [DecidableEq F] (id : String → Except String Nat) where
  sources : List (Chip F)
  checked : Checked sources id

/-- The exporter certifies the entire partition, including chips that retain
their original physical layout. No source member may be dropped or replaced. -/
def PlanCertificate (source : Circuit.System F) (singles : List (Chip F))
    (groups : List (Packed F id)) : Prop :=
  (∀ c ∈ singles, source.findChip? c.name = some c) ∧
  (∀ p ∈ groups, ∀ c ∈ p.sources, source.findChip? c.name = some c) ∧
  (∀ c ∈ source.chips, c ∈ singles ∨ ∃ p ∈ groups, c ∈ p.sources)

instance (source : Circuit.System F) (singles : List (Chip F))
    (groups : List (Packed F id)) : Decidable (PlanCertificate source singles groups) := by
  letI (c : Chip F) (cs : List (Chip F)) : Decidable (c ∈ cs) :=
    decidable_of_iff (∃ d ∈ cs, d = c) (by simp)
  unfold PlanCertificate
  infer_instance

/-- Executable boolean checker for `PlanCertificate`. -/
def checkPlanCertificate (source : Circuit.System F) (singles : List (Chip F))
    (groups : List (Packed F id)) : Bool :=
  singles.all (fun c => decide (source.findChip? c.name = some c)) &&
    groups.all (fun p => p.sources.all fun c => decide (source.findChip? c.name = some c)) &&
    source.chips.all (fun c =>
      singles.any (fun d => decide (d = c)) ||
        groups.any (fun p => p.sources.any fun d => decide (d = c)))

structure Plan (source : Circuit.System F) (id : String → Except String Nat) where
  singles : List (Chip F)
  groups : List (Packed F id)
  certificate : PlanCertificate source singles groups

def preparePlan (source : Circuit.System F) (id : String → Except String Nat)
    (groups : List (Packed F id)) : Except String (Plan source id) := do
  let names := groups.flatMap fun p => p.sources.map Chip.name
  let singles := source.chips.filter fun c => !names.contains c.name
  if h : PlanCertificate source singles groups then return ⟨singles, groups, h⟩
  else throw "grouping partition does not preserve the physical source circuits"

variable {source : Circuit.System F}

def Plan.LocalRule (plan : Plan source id) (rom : WireROM F)
    (root : Message F) (premises : List (Message F)) : Prop :=
  (∃ c ∈ plan.singles, c.LocalRule rom root premises) ∨
    ∃ p ∈ plan.groups, p.checked.layout.RowRule rom root premises

/-- The same finite-derivation contract used by the compiler. Each group rule
reads its actual emitted equations and shared call/memory message words. -/
inductive Plan.Derives (plan : Plan source id) (rom : WireROM F) : Message F → Prop
  | node {root premises} (rule : plan.LocalRule rom root premises)
      (children : ∀ message ∈ premises, plan.Derives rom message) : plan.Derives rom root
  | table {message} (member : source.MapClaim message) : plan.Derives rom message

end Aiur.Optimized.Grouping

namespace Aiur.Optimized.Physical
open Circuit
variable {F : Type} [Field F] [DecidableEq F]
variable {id : String → Except String Nat}

end Aiur.Optimized.Physical

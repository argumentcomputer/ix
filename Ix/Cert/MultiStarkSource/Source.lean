import Ix.Cert.MultiStarkSource.RecursionProgram
import IxVM_A.Static
import Aiur.Modules.Correctness
import Aiur.Generic.Observe

set_option autoImplicit false

/-! # The MultiStark programs' prepared sources

`Aggregate.source` and `Recursion.source` are the checked sources (`Aiur.Generic.Source`)
of the prepared aggregator and recursive verifier: their emitted programs
(`Ix.Cert.MultiStarkSource.Program`) with the static table program of the byte tables,
`IxVM_A.coreTables`, which `IxVM_A.tablesChecked` proves typechecks from the tables'
generator. Both programs' maps are IxVM's (`Aggregate.maps_eq`, `Recursion.maps_eq`), so
the static table program, which reads only the tables and the maps, is the same.

## Prepared programs

A `Modules.Prepared MultiStark.aggregateProgram` carries a source that `Generic.prepare`
made of some assembly of the program's modules. An assembly may list module instances in
any order and may keep unreachable ones, so the type does not fix the source. `Matches`
names the source of the deployed preparation: its prepared program is the emitted one and
its static tables are the byte tables. Under it, the prepared source is `source`
(`Matches.source_eq`), and every semantic statement about the prepared program
(`Prepared.EvalFn`, `Prepared.ObsFn`) is one about `source.world` (`Matches.evalFn`,
`Matches.obsFn`). -/

namespace MultiStarkSource
open Aiur Aiur.Generic

open MultiStark (F)

namespace Aggregate

/-- The aggregator's maps are IxVM's: the `UInt8` maps of the byte tables. -/
theorem maps_eq : maps = IxVM_A.maps := rfl

/-- **The prepared aggregator's source.** -/
def source : Generic.Source F := ⟨program, IxVM_A.coreTables, IxVM_A.tablesChecked⟩

/-- The world of the aggregator's source semantics. -/
abbrev W : SourceSemantics.World F := source.world

/-- **The deployed preparation**: the prepared source's program is the emitted aggregator
and its static tables are the byte tables. -/
def Matches (prepared : Modules.Prepared MultiStark.aggregateProgram) : Prop :=
  prepared.environment.source.program = program ∧
    prepared.environment.source.tables = IxVM_A.coreTables

/-- **A matching preparation's source is `source`.** -/
theorem Matches.source_eq {prepared : Modules.Prepared MultiStark.aggregateProgram}
    (m : Matches prepared) : prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c =>
    rw [hs] at hp ht
    simp only at hp ht
    subst hp ht
    rfl

theorem Matches.world_eq {prepared : Modules.Prepared MultiStark.aggregateProgram}
    (m : Matches prepared) : prepared.environment.source.world = W := by
  rw [m.source_eq]

/-- **An entry's derivation in a matching preparation** is one in `W`. -/
theorem Matches.evalFn {prepared : Modules.Prepared MultiStark.aggregateProgram}
    (m : Matches prepared) {name : String} {args : List (SourceValue F)} {value : SourceValue F}
    {heap : Heap F} (ev : prepared.EvalFn name args value heap) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.EvalFn W entry.resolved.name args [] value heap := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

/-- **An entry's observed derivation in a matching preparation** is one in `W`. -/
theorem Matches.obsFn {prepared : Modules.Prepared MultiStark.aggregateProgram}
    (m : Matches prepared) {name : String} {args : List (SourceValue F)} {value : SourceValue F}
    {heap : Heap F} {calls : List (SourceSemantics.Call F)}
    (ev : prepared.ObsFn name args value heap calls) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.ObsFn W entry.resolved.name args [] value heap calls := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

end Aggregate

namespace Recursion

/-- The recursive verifier's maps are IxVM's. -/
theorem maps_eq : maps = IxVM_A.maps := rfl

/-- **The prepared recursive verifier's source.** -/
def source : Generic.Source F := ⟨program, IxVM_A.coreTables, IxVM_A.tablesChecked⟩

/-- The world of the recursive verifier's source semantics. -/
abbrev W : SourceSemantics.World F := source.world

/-- **The deployed preparation** of the recursive verifier. -/
def Matches (prepared : Modules.Prepared MultiStark.recursionProgram) : Prop :=
  prepared.environment.source.program = program ∧
    prepared.environment.source.tables = IxVM_A.coreTables

/-- **A matching preparation's source is `source`.** -/
theorem Matches.source_eq {prepared : Modules.Prepared MultiStark.recursionProgram}
    (m : Matches prepared) : prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c =>
    rw [hs] at hp ht
    simp only at hp ht
    subst hp ht
    rfl

theorem Matches.world_eq {prepared : Modules.Prepared MultiStark.recursionProgram}
    (m : Matches prepared) : prepared.environment.source.world = W := by
  rw [m.source_eq]

/-- **An entry's derivation in a matching preparation** is one in `W`. -/
theorem Matches.evalFn {prepared : Modules.Prepared MultiStark.recursionProgram}
    (m : Matches prepared) {name : String} {args : List (SourceValue F)} {value : SourceValue F}
    {heap : Heap F} (ev : prepared.EvalFn name args value heap) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.EvalFn W entry.resolved.name args [] value heap := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

/-- **An entry's observed derivation in a matching preparation** is one in `W`. -/
theorem Matches.obsFn {prepared : Modules.Prepared MultiStark.recursionProgram}
    (m : Matches prepared) {name : String} {args : List (SourceValue F)} {value : SourceValue F}
    {heap : Heap F} {calls : List (SourceSemantics.Call F)}
    (ev : prepared.ObsFn name args value heap calls) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.ObsFn W entry.resolved.name args [] value heap calls := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

end Recursion

/-- The two sources have the same static tables. -/
theorem recursion_tables_eq : Recursion.source.tables = Aggregate.source.tables := rfl

end MultiStarkSource

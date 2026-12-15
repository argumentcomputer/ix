import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines
import Ix.Cert.ProgramBridge.WideCompressWrapProgram
import Aiur.Generic.ProgramLawfulBEq

/-!
# The `Matches` hypotheses from the Boolean a run prints (`Refine.EndToEnd.MatchesOfBEq`)

Every hop package of the multi-hop theorems carries a hypothesis `Matches prep`: the prepared
source of the deployed program has the program and the static tables the refinement proofs are
about. It is a pair of equations. The runners evaluate it with `==`
(`Scripts/CheckWideHopPins.lean`, `Scripts/CheckHop1SegLink.lean`: the line `matches`;
`Scripts/CheckNarrowMatches.lean`: the line `matches` of each program), and `==` on programs is
a derived `BEq`.

`Aiur.Generic.ProgramLawfulBEq` proves that this `==` is equality. Here is the consequence for
each of the six `Matches` predicates: the Boolean the runner prints, equal to `true`, is the
hypothesis.

| predicate | program | runner |
|---|---|---|
| `MultiStarkSource.WideCW.Matches` | `MultiStark.compressWrapProgram` | `CheckWideHopPins`, `CheckHop1SegLink` |
| `MultiStarkSource.Aggregate.Matches` | `MultiStark.aggregateProgram` | `CheckNarrowMatches aggregate` |
| `MultiStarkSource.Recursion.Matches` | `MultiStark.recursionProgram` | `CheckNarrowMatches recursion` |
| `Refine.Outer.NarrowRec.Matches` | `StarkShrinkNarrow.recursionProgram` | `CheckNarrowMatches narrow-recursion` |
| `Refine.Outer.NarrowCW.Matches` | `StarkShrinkNarrow.compressWrapProgram` | `CheckNarrowMatches narrow-compress-wrap` |
| `Refine.Outer.NarrowFixedHop.Matches key` | `StarkShrinkNarrow.FixedHopKey.program key` | `CheckNarrowMatches fixed-hop <key file>` |
-/

set_option autoImplicit false

namespace Refine.EndToEnd.MatchesOfBEq

open Aiur

/-- The wide statement-root wrapper (hop 1 of the shipped ladder). -/
theorem wideCW_matches_of_beq {prep : Modules.Prepared MultiStark.compressWrapProgram}
    (h : (prep.environment.source.program == MultiStarkSource.WideCW.program &&
      prep.environment.source.tables == IxVM_A.coreTables) = true) :
    MultiStarkSource.WideCW.Matches prep :=
  Aiur.Generic.program_tables_eq_of_beq h

/-- The aggregator. -/
theorem aggregate_matches_of_beq {prep : Modules.Prepared MultiStark.aggregateProgram}
    (h : (prep.environment.source.program == MultiStarkSource.Aggregate.program &&
      prep.environment.source.tables == IxVM_A.coreTables) = true) :
    MultiStarkSource.Aggregate.Matches prep :=
  Aiur.Generic.program_tables_eq_of_beq h

/-- The recursive verifier. -/
theorem recursion_matches_of_beq {prep : Modules.Prepared MultiStark.recursionProgram}
    (h : (prep.environment.source.program == MultiStarkSource.Recursion.program &&
      prep.environment.source.tables == IxVM_A.coreTables) = true) :
    MultiStarkSource.Recursion.Matches prep :=
  Aiur.Generic.program_tables_eq_of_beq h

/-- The narrow recursive verifier. -/
theorem narrowRec_matches_of_beq
    {prep : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram}
    (h : (prep.environment.source.program == Refine.Outer.NarrowRec.program &&
      prep.environment.source.tables == IxVM_A.coreTables) = true) :
    Refine.Outer.NarrowRec.Matches prep :=
  Aiur.Generic.program_tables_eq_of_beq h

/-- The narrow statement-root wrapper. -/
theorem narrowCW_matches_of_beq
    {prep : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram}
    (h : (prep.environment.source.program == Refine.Outer.NarrowCW.program &&
      prep.environment.source.tables == IxVM_A.coreTables) = true) :
    Refine.Outer.NarrowCW.Matches prep :=
  Aiur.Generic.program_tables_eq_of_beq h

/-- The fixed hop at a predecessor key (hops 2, 3 and 4 of the shipped ladder). -/
theorem narrowFixedHop_matches_of_beq {key : ByteArray}
    {prep : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)}
    (h : (prep.environment.source.program == Refine.Outer.NarrowFixedHop.program key &&
      prep.environment.source.tables == Refine.Outer.NarrowFixedHop.coreTables key) = true) :
    Refine.Outer.NarrowFixedHop.Matches key prep :=
  Aiur.Generic.program_tables_eq_of_beq h

/-! ## Axiom fence -/

/-- info: 'Refine.EndToEnd.MatchesOfBEq.wideCW_matches_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wideCW_matches_of_beq

/-- info: 'Refine.EndToEnd.MatchesOfBEq.narrowFixedHop_matches_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrowFixedHop_matches_of_beq

end Refine.EndToEnd.MatchesOfBEq

import MultiStark.ProgramBase
import Aiur.Modules.Frontend
import Aiur.Library.Blake2b512
import Aiur.Library.Option
import Aiur.Library.Field.Goldilocks
import Aiur.Library.Field.GoldilocksExt5
import MultiStark.Modules.B2M16
import MultiStark.Modules.StarkIO
import MultiStark.Modules.V7.Primitives
import MultiStark.Modules.V7.TranscriptV7
import MultiStark.Modules.V7.MmcsV7
import MultiStark.Modules.V7.PcsFriExt5
import MultiStark.Modules.V7.ProofDeserializeV7
import MultiStark.Modules.V7.VkDigestV7
import MultiStark.Modules.V7.SystemDeserializeV7
import MultiStark.Modules.V7.ChallengerV7
import MultiStark.Modules.V7.MmcsMultiV7
import MultiStark.Modules.V7.PcsV7
import MultiStark.Modules.V7.RomAdmissionV7
import MultiStark.Modules.V7.BatchVerifierV7
import MultiStark.Modules.V7.AggregationV7
import MultiStark.Modules.V7.AggregateV7Entry

/-! Protocol `v7` (`Fp^5` + `BLAKE2b-512` + `B2M16`) recursive multi-stark aggregator
as an ordinary Aiur program, decoupled from Protocol `v6` (`MultiStark.Program`). -/
namespace MultiStark
open Aiur

/-- Protocol `v7` recursive aggregator source modules (`Fp^5` + `BLAKE2b-512` + `B2M16`,
ZERO `Fp^3` and ZERO `BLAKE3`). -/
def aggregateV7Source : Modules.Program Nat :=
  [Source.b2m16, Source.starkIO,
    V7.primitives, V7.transcriptV7, V7.mmcsV7, V7.pcsFriExt5,
    V7.proofDeserializeV7, V7.vkDigestV7, V7.systemDeserializeV7,
    V7.challengerV7, V7.mmcsMultiV7, V7.pcsV7, V7.romAdmissionV7,
    V7.batchVerifierV7, V7.aggregationV7, V7.aggregateV7Entry].foldl Modules.Program.append {}

/-- Library templates for Protocol `v7` recursive aggregation: `U32` + `U64` + `List` + `Field` +
`Bytes` + `Option` + `Goldilocks` + `GoldilocksExt5` + `Blake2b512` (NO `Blake3`!). -/
def aggregateV7Libraries : Modules.Program Nat :=
  Library.U32.templates
    |>.append Library.U64.declarations
    |>.append Library.List.declarations
    |>.append Library.Field.declarations
    |>.append Library.Bytes.declarations
    |>.append Library.Option.declarations
    |>.append Library.Field.Goldilocks.declarations
    |>.append Library.Field.GoldilocksExt5.declarations
    |>.append Library.Blake2b512.declarations

#aiur_check aggregateV7Libraries.append aggregateV7Source

theorem u64_compatible_v7 : Library.U64.Compatible F :=
  Library.U64.compatible_of_charP F modulus (by decide)

/-- `source` over Goldilocks with the Protocol `v7` libraries (`GoldilocksExt5` + `Blake2b512`,
NO `Blake3`). -/
def withAggregateV7Libraries (source : Modules.Program Nat) : Modules.Program F :=
  Library.U32.Goldilocks.program
    |>.append (Library.U64.specialize F u64_compatible_v7)
    |>.append (Library.List.declarations.toField F)
    |>.append (Library.Field.declarations.toField F)
    |>.append (Library.Bytes.declarations.toField F)
    |>.append (Library.Option.declarations.toField F)
    |>.append Library.Field.Goldilocks.program
    |>.append (Library.Field.GoldilocksExt5.declarations.toField F)
    |>.append (Library.Blake2b512.declarations.toField F)
    |>.append (source.toField F)

/-- Entry point of the Protocol `v7` recursive aggregator. -/
def aggregateV7Entry : String := "MultiStark::ix_aggr_v7"

/-- Protocol `v7` (`Fp^5` + `BLAKE2b-512` + `B2M16`) recursive aggregator program,
with entry point `MultiStark::ix_aggr_v7`. -/
def aggregateV7Program : Modules.Program F := withAggregateV7Libraries aggregateV7Source

/-- Source identity of the Protocol `v7` recursive aggregator (`stark-export digest --aggregate-v7`). -/
def aggregateV7Digest : String := aiur_eval% hexDigest (reprStr aggregateV7Program)

end MultiStark

import Aiur.Modules.Frontend
import Aiur.Library.Blake3.Goldilocks
import Aiur.Library.Blake2b512
import Aiur.Library.Option
import Aiur.Library.Field.Goldilocks
import Aiur.Library.Field.GoldilocksExt5
import Blake3.Rust
import MultiStark.Modules.ProofDeserialize
import MultiStark.Modules.SystemDeserialize
import MultiStark.Modules.VkDigest
import MultiStark.Modules.Pcs
import MultiStark.Modules.B2M16
import MultiStark.Modules.Aggregation
import MultiStark.Modules.StarkIO
import MultiStark.Modules.StarkHash
import MultiStark.Modules.Mmcs
import MultiStark.Modules.StarkVerifier
import MultiStark.Modules.Transcript
import MultiStark.Modules.Recursion
import MultiStark.Modules.Aggregate
import MultiStark.Modules.CompressWrap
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

/-! Recursive multi-stark verification as an ordinary Aiur program. This package
selects Goldilocks explicitly, including its degree-two extension and Blake3
transcript. It introduces no compiler or semantic primitives.

The programs share one copy of the verifier: the recursive
verifier, with entry point `MultiStark::verify_multi_stark_proof`, and the
aggregator, which adds `Aggregation`, with entry point `MultiStark::ix_aggr`.
The compression wrapper adds `CompressWrap::verify_root`, whose statement
keeps the root key and claims behind a single domain-separated public digest.
The modules are the Lean files under `MultiStark/MultiStark/Modules/`, written
in Formal Aiur's module language as Lean syntax (`aiur⟦ … ⟧`) and elaborated
when this package is built. They are the source of truth. -/
namespace MultiStark
open Aiur

abbrev modulus := Library.U32.Goldilocks.modulus
abbrev F := Library.U32.Goldilocks.F

/-- The recursive verifier's modules, in the order they are composed. -/
def recursionSource : Modules.Program Nat :=
  [Source.proofDeserialize, Source.systemDeserialize, Source.vkDigest, Source.pcs, Source.starkIO,
    Source.starkHash, Source.mmcs, Source.starkVerifier, Source.transcript,
    Source.recursion].foldl Modules.Program.append {}

/-- The aggregator's modules, in the order they are composed. -/
def aggregateSource : Modules.Program Nat :=
  [Source.proofDeserialize, Source.systemDeserialize, Source.vkDigest, Source.pcs,
    Source.b2m16, Source.aggregation, Source.starkIO, Source.starkHash, Source.mmcs,
    Source.starkVerifier, Source.transcript, Source.aggregate].foldl Modules.Program.append {}

/-- The generic root verifier with a domain-separated compression statement. -/
def compressWrapSource : Modules.Program Nat :=
  recursionSource.append Source.compressWrap

/-- The library templates the recursive verifier and compression wrapper use. -/
def libraries : Modules.Program Nat :=
  Library.Blake3.templates.append Library.Option.declarations
    |>.append Library.Field.Goldilocks.declarations

/-- The library templates the aggregator uses (adding RFC 7693 `Blake2b512` for native
64-byte `B2M16`, reusing 100% of `UInt8`'s fixed lookup tables with zero new tables). -/
def aggregateLibraries : Modules.Program Nat :=
  libraries.append Library.Blake2b512.declarations

-- The modules check against the libraries when this file is built.
#aiur_check libraries.append recursionSource
#aiur_check aggregateLibraries.append aggregateSource
#aiur_check libraries.append compressWrapSource

/-- `source` over Goldilocks, with the shared hash, option and extension-field
libraries. -/
def withLibraries (source : Modules.Program Nat) : Modules.Program F :=
  Library.Blake3.Goldilocks.program.append (Library.Option.declarations.toField F)
    |>.append Library.Field.Goldilocks.program
    |>.append (source.toField F)

/-- `source` over Goldilocks, with the shared libraries plus `Blake2b512` for `B2M16`. -/
def withAggregateLibraries (source : Modules.Program Nat) : Modules.Program F :=
  Library.Blake3.Goldilocks.program.append (Library.Option.declarations.toField F)
    |>.append Library.Field.Goldilocks.program
    |>.append (Library.Blake2b512.declarations.toField F)
    |>.append (source.toField F)

/-- The recursive verifier, with entry point `MultiStark::verify_multi_stark_proof`. -/
def recursionProgram : Modules.Program F := withLibraries recursionSource

/-- The aggregator, with entry point `MultiStark::ix_aggr`. -/
def aggregateProgram : Modules.Program F := withAggregateLibraries aggregateSource

/-- A compression wrapper whose public prefix is independent of the root key. -/
def compressWrapProgram : Modules.Program F := withLibraries compressWrapSource

/-- BLAKE3, in lowercase hex, of `text`. -/
def hexDigest (text : String) : String :=
  String.join ((Blake3.Rust.hash text.toUTF8).val.toList.map fun b =>
    let digits := Nat.toDigits 16 b.toNat
    String.ofList (if digits.length < 2 then '0' :: digits else digits))

/-- The recursive verifier's identity: BLAKE3 of `reprStr recursionProgram`,
computed when this file is compiled. `stark-export digest` prints it, and
`ix` keys its artifact cache by it. -/
def recursionDigest : String := aiur_eval% hexDigest (reprStr recursionProgram)

/-- The aggregator's identity, as `recursionDigest` is the recursive verifier's.
`stark-export digest --aggregate` prints it. -/
def aggregateDigest : String := aiur_eval% hexDigest (reprStr aggregateProgram)

/-- Source identity of the compression wrapper, including its verifier libraries. -/
def compressWrapDigest : String := aiur_eval% hexDigest (reprStr compressWrapProgram)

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

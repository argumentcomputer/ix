import MultiStark.ProgramV7
import MultiStark.FunctionGroups
import Aiur.Artifact
import Aiur.Trace.Export

/-! Compiled Protocol `v7` recursive aggregator package (`MultiStark::ix_aggr_v7`),
parallel to `MultiStark.Package` without touching `Package.lean`. -/

namespace MultiStark.V7
open Aiur

/-- `pair_inputs`-backed replacement for `UInt8::from_field` (`let (b, _) = from_fields(x, 0); b`),
used by `stripUnusedU8Tables` so `StarkIO::read_byte_stream` needs zero `byte_inputs` lookups. -/
private def u8FromFieldReplacement : Modules.Program Nat := aiur⟦
module UInt8 {
  inline fn from_field(x: Field) -> U8 {
    let (b, _) = from_fields(x, 0);
    b
  }
}
⟧

/-- Prune unused `UInt8` lookup tables (`byte_inputs` `h=9`, `sum_inputs` `h=10`, and unused
`pair_inputs` columns `pair_adds`, `pair_muls`, `pair_xor_parts4`) from a Protocol `v7`
aggregator program, retaining ONLY `<table:UInt8::pair_inputs>` (`h=16`) with its 4 active
maps (`range_pair`, `raw_xor`, `raw_sub`, `raw_xor_split7`).

Eliminates two preprocessed heights (`h=9, 10`) from every shard (collapsing pure-shard
`mla=4, lfp=8` FRI to 3 rounds `[4, 4, 4]`), shrinks `pair_inputs` from `53 -> 32` cols
(`s2w: 20 -> 10` = 1 BLAKE2b block/query), and is checked end-to-end by `Modules.prepare`. -/
def stripUnusedU8Tables (prog : Modules.Program MultiStark.F) : Modules.Program MultiStark.F :=
  let keepU8Tables : List String :=
    ["pair_inputs", "pair_units", "pair_xors", "pair_subs", "pair_xor_parts7"]
  let keepU8Maps : List String :=
    ["range_pair", "raw_xor", "raw_sub", "raw_xor_split7"]
  let dropU8Fns : List String :=
    ["bit_decomposition", "add", "mul", "xor_split4", "xor_split4_check_right", "join4", "split_sum"]
  let dropU32Fns : List String := ["xor_rotr12", "add_xor_rotr12"]
  let dropU64Fns : List String := ["add", "wrapping_succ", "saturating_pred", "sub_with_borrow"]
  let dropB2M16Fns : List String := ["hash_chunks", "hash", "bytes_to_addr"]
  let extraU8Fns : List (Generic.Function MultiStark.F) :=
    match (u8FromFieldReplacement.toField MultiStark.F).findModule? "UInt8" with
    | some m => match m.body with
      | .definitions d => d.program.functions
      | .alias _ => []
    | none => []
  { prog with
    modules := prog.modules.map fun m =>
      match m.name, m.body with
      | "UInt8", .definitions d =>
        { m with
          signature := none
          body := .definitions { d with program := { d.program with
            tables := d.program.tables.filter (fun t => keepU8Tables.contains t.name)
            maps := d.program.maps.filter (fun mp => keepU8Maps.contains mp.name)
            functions := d.program.functions.filter (fun f => !dropU8Fns.contains f.name) ++ extraU8Fns } } }
      | "UInt32", .definitions d =>
        { m with
          signature := none
          body := .definitions { d with program := { d.program with
            functions := d.program.functions.filter (fun f => !dropU32Fns.contains f.name) } } }
      | "UInt64", .definitions d =>
        { m with
          body := .definitions { d with program := { d.program with
            functions := d.program.functions.filter (fun f => !dropU64Fns.contains f.name) } } }
      | "B2M16", .definitions d =>
        { m with
          body := .definitions { d with program := { d.program with
            functions := d.program.functions.filter (fun f => !dropB2M16Fns.contains f.name) } } }
      | _, _ => m }

/-- Compact single-table (`UInt8::pair_inputs`-only) Protocol `v7` recursive aggregator program. -/
def aggregateV7CompactProgram : Modules.Program MultiStark.F :=
  stripUnusedU8Tables MultiStark.aggregateV7Program

/-- Source identity of the compact Protocol `v7` recursive aggregator. -/
def aggregateV7CompactDigest : String :=
  aiur_eval% MultiStark.hexDigest (reprStr aggregateV7CompactProgram)

/-- Compile `aggregateV7CompactProgram` (`MultiStark::ix_aggr_v7`) into an
`Aiur.Artifact` package (bytecode + optional certified circuits and witness population plans). -/
def compileAggregateV7Package
    (groups : List (String × List String) := MultiStark.aggregateV7FunctionGroups)
    (trace : Bool := true) : IO ByteArray := do
  let prepared ← IO.ofExcept (Modules.prepare aggregateV7CompactProgram [MultiStark.aggregateV7Entry])
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallel MultiStark.modulus ZMod.val
        prepared.environment.source prepared.entries exported groups
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.package exported MultiStark.modulus ZMod.val circuits)

end MultiStark.V7

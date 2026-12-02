import Aiur.MultiStarkBridge

set_option autoImplicit false

/-! # Lowered Aiur systems proved over several shards

`Aiur.MultiStarkBridge.LoweredSystemSatisfied` describes a lowered system with one trace per
circuit. A batch proof has several shards, and a circuit may be active in any number of them,
with one trace per shard in which it is active. This file states the sharded form: every
circuit of `lowerFullSystem` has a list of traces (`traces`, circuit-major: entry `ci` lists
the traces of circuit `ci` over the shards in which it is active), the constraints hold on
every row of every trace, and the global trimmed LogUp ledger, summed over all traces of all
circuits, the root claim and the boundary ledger, vanishes.

A trace is a separate trace domain: transition constraints relate consecutive rows of one
trace only. The ROM circuits use them (`lowerKLaneRomCircuit`), so the traces of one ROM width
cannot be concatenated into one trace in general; the sharded statement keeps them apart.

## Main definitions

* `shardedLedger`: the ledger of a circuit over a list of traces.
* `LoweredSystemSatisfiedSharded`: the sharded satisfaction predicate.
* `extractWidthROMSharded`: the ROM read off the ROM traces of every shard.
* `fnShardsOf`, `tblShardsOf`, `romShardsOf`: the function, fixed-table and ROM slices.
* `shardedBudget`, `shardedRows`: the lookup budget and the number of rows.
-/

namespace Ix.Cert.IxVMBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode)
open Aiur.Tiling.Grouped (allChips circuitNames)

variable {F : Type} [Field F] [DecidableEq F]

/-- The LogUp ledger of the circuit `c` over the traces `trs`. -/
noncomputable def shardedLedger (c : CompiledCircuit F) (trs : List (CircuitTrace F)) :
    Ledger F :=
  (trs.map (circuitLedger c)).sum

/-- The lookup budget of a sharded system (`1 + ∑ H · lookups` over every trace). -/
def shardedBudget (circuits : List (CompiledCircuit F))
    (traces : List (List (CircuitTrace F))) : Nat :=
  1 + (List.zipWith (fun c trs => (trs.map fun tr => tr.height * c.lookups.length).sum)
    circuits traces).sum

/-- The number of rows of every trace. -/
def shardedRows (traces : List (List (CircuitTrace F))) : Nat :=
  (traces.map totalRows).sum

/-- The traces of the function circuits of `lowerPlanFunctionsOrdered callableId plan`. -/
def fnShardsOf {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (traces : List (List (CircuitTrace F))) : List (List (CircuitTrace F)) :=
  traces.take (lowerPlanFunctionsOrdered callableId plan).length

/-- The traces of the fixed-table circuits of `lowerFixedTables fixedMaps logBlowup`. -/
def tblShardsOf {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    (traces : List (List (CircuitTrace F))) : List (List (CircuitTrace F)) :=
  (traces.drop (lowerPlanFunctionsOrdered callableId plan).length).take
    (lowerFixedTables (F := F) fixedMaps logBlowup).length

/-- The traces of the ROM circuits of `lowerRomCircuitsWithLayout romWidths segmented romLayout`. -/
def romShardsOf {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    (traces : List (List (CircuitTrace F))) : List (List (CircuitTrace F)) :=
  traces.drop ((lowerPlanFunctionsOrdered callableId plan).length +
    (lowerFixedTables (F := F) fixedMaps logBlowup).length)

/-- The ROM read off the ROM traces: for each width, the entries of each of its traces, in
order. -/
def extractWidthROMSharded (romWidths : List Nat) (layout : RomLayout)
    (romTraces : List (List (CircuitTrace F))) : WidthROM F :=
  ⟨(List.zipWith (fun w trs => trs.flatMap (extractRomEntries w layout)) romWidths
    romTraces).flatten⟩

/-- Fixed-table validity on every trace of every fixed-table circuit: on every row of a
non-empty table, every lookup tuple lies in the encoded map claims of the source. -/
def FixedTablesValidSharded (source : Circuit.System F) (callableId : String → Nat)
    (tblInputs : List (CircuitInput F)) (tblTraces : List (List (CircuitTrace F))) : Prop :=
  List.Forall₂ (fun inp trs => ∀ tr ∈ trs,
    0 < inp.preprocessed.height →
      ∀ r < tr.height, ∀ l ∈ inp.lookups,
        l.args.map (tr.evalExpr r) ∈ source.mapClaims.map (encode callableId))
    tblInputs tblTraces

/-- **A lowered system satisfied over several shards**: the sharded form of
`LoweredSystemSatisfied`. `traces` has one list of traces per circuit of `lowerFullSystem`;
every row of every trace satisfies the circuit's constraints, every trace of a non-empty
fixed table has its lookups in the map claims, every chip passes `checkChipEnables`, the
boundary ledger is supported on `memsegTag`, and the trimmed LogUp ledger of every trace of
every circuit, the root claim and the boundary ledger is zero. -/
structure LoweredSystemSatisfiedSharded {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (List (CircuitTrace F))) : Prop where
  airOk : List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr)
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
    traces
  fixedValid : FixedTablesValidSharded source callableId
    (lowerFixedTables (F := F) fixedMaps logBlowup)
    (tblShardsOf callableId plan fixedMaps logBlowup traces)
  enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true
  boundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : F)
  logupBalanced :
    Finsupp.mapDomain trimZeros
      ((List.zipWith shardedLedger
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree
            romLayout)
          traces).sum +
        Finsupp.single (encode callableId root) 1 +
        boundaryLedger) = 0

end Ix.Cert.IxVMBridge

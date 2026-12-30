import Ix.Cert.ProgramBridge.OuterSem
import Ix.Cert.ProgramBridge.OuterRom

set_option autoImplicit false

/-! # The link between an outer key and one entry of a Goldilocks Aiur program

`OuterLink source entry key sys T idx argsOf wordsOf` is `ProgramLink` for the outer lowering
of the 1-hop STARK shrinker: the key's system `sys` (without stage-1 pinning) and fixed traces `T`
are linked to `lowerFullSystem` of a certified compilation at blowup `2 ^ logBlowup` with
UNSEGMENTED vectorized ROM circuits, and to the lowered fixed tables of the program. In place of
the row-policy facts of the batch link it carries three bounds on the system, each a product with
the largest trace height `2 ^ sys.maxLogDegree`:

* `rowsBound`: the circuits of `sys`, at most one trace each in one shard, have at most
  `2 ^ 39` rows in all;
* `romBound`: the ROM circuits, one trace each, hold at most `2 ^ 39` entries;
* `lookupBound`: the lookup budget of the circuits stays below `2 ^ 63`;
* `twoMax`: the largest log trace height is within the two-adicity of Goldilocks.

The root-message facts are those of the batch link (`RootFactsOf`).
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (checkChipEnables)
open Aiur.Tiling.Grouped (allChips circuitNames)

/-- The lookups of the circuits of a system, summed. -/
def sysLookups (sys : System Goldilocks Digest) : ℕ :=
  ((List.range sys.circuits.size).map fun ci => (sys.circuits.getD ci default).graph.lookups.size).sum

/-- The lanes of the vectorized ROM circuits of the widths `romWidths`, summed. -/
def romLanesSum (romWidths : List ℕ) : ℕ :=
  (romWidths.map (romLayoutLanes .vectorized)).sum

/-- The three bounds of an outer system (see the module docstring), as one runnable test. -/
def outerBoundsOkB (sys : System Goldilocks Digest) (romWidths : List ℕ) : Bool :=
  decide (sys.circuits.size * 2 ^ sys.maxLogDegree ≤ 2 ^ 39) &&
    decide (romLanesSum romWidths * 2 ^ sys.maxLogDegree ≤ 2 ^ 39) &&
    decide (sysLookups sys * 2 ^ sys.maxLogDegree + 1 < 2 ^ 63)

/-- **The link between an outer key and the entry `entry` of `source`** (see the module
docstring). -/
structure OuterLink (source : Aiur.Generic.Source Fp) (entry : String) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks) (idx : ℕ) {Pub : Type}
    (argsOf : Pub → List (SourceValue Fp)) (wordsOf : Pub → List Fp) where
  logBlowup : ℕ
  id : String → Except String Nat
  cert : CompiledCertOf source entry id
  callableId : String → Nat
  idOk : ∀ x n, id x = .ok n → n = callableId x
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  names : (circuitNames cert.plan).Nodup
  romNodup : romWidths.Nodup
  romWidthsLt : ∀ w ∈ romWidths, w < 2 ^ 63
  memWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  enables : ∀ c ∈ allChips cert.plan, checkChipEnables c = true
  sem : Ix.Cert.IxVMBridge.KeyGraphSem sys
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false 3 .vectorized)
  fixedSem : Ix.Cert.IxVMBridge.FixedTableSem sys T (Depth.system cert.cfg cert.prepared.system)
    callableId (lowerPlanFunctionsOrdered callableId cert.plan).length
    (lowerFixedTables (F := Fp) fixedMaps logBlowup)
  rowsBound : sys.circuits.size * 2 ^ sys.maxLogDegree ≤ 2 ^ 39
  romBound : romLanesSum romWidths * 2 ^ sys.maxLogDegree ≤ 2 ^ 39
  lookupBound : sysLookups sys * 2 ^ sys.maxLogDegree + 1 < 2 ^ 63
  twoMax : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks)
  root : RootFactsOf cert callableId idx argsOf wordsOf

theorem outerBoundsOkB_spec {sys : System Goldilocks Digest} {romWidths : List ℕ}
    (h : outerBoundsOkB sys romWidths = true) :
    sys.circuits.size * 2 ^ sys.maxLogDegree ≤ 2 ^ 39 ∧
      romLanesSum romWidths * 2 ^ sys.maxLogDegree ≤ 2 ^ 39 ∧
      sysLookups sys * 2 ^ sys.maxLogDegree + 1 < 2 ^ 63 := by
  simp only [outerBoundsOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Ix.Cert.ProgramBridge

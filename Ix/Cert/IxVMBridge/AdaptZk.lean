import Ix.Cert.IxVMBridge.Adapt
import CryptixProofs.CertiFRI.Exec.Stark.PlainBaseZk
import CryptixProofs.CertiFRI.Exec.Stark.StatementFieldZk

set_option autoImplicit false

/-! # From the CertiFRI hiding one-shard statement to the sharded Aiur statement

`Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk` is the statement CertiFRI proves
for an accepted hiding proof of one shard. It gives a tuple `V` of base-field polynomials of
degree at most `2 ^ (k + 1)` per active circuit (the coefficients beyond `2 ^ k` are the hiding
randomness), base-field tables `t i` equal to the stage-1 coordinates of `V` on the trace domain,
with the fixed traces as fixed columns and every zero vanishing on every row, and the lookup
messages of the stage-1 projection of `V` on the trace domain, with the claims and messages of the
batch, `Balanced` in `Fp3Model`.

The non-hiding adapter `loweredSystemSatisfiedSharded_of_fieldPlainBase` uses of its statement
only the balance and three facts about the tables, never the degree bound `≤ 2 ^ k` that a hiding
tuple does not meet. This file states those facts as hypotheses
(`loweredSystemSatisfiedSharded_of_tables`) and derives them from the hiding statement, with the
tables re-indexed from the active circuits of the one header to the pairs of `shardPairs`
(`loweredSystemSatisfiedSharded_of_fieldPlainFixedBaseZk`).
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark.Model (sweep circuitItems)
open Aiur Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode)
open Aiur.Tiling.Grouped (allChips)
open Ix.Cert.MultiStark (Fp itemsLedger itemsLedger_append compiledCircuitItems
  itemsLedger_compiledCircuitItems trimmed_ledger_zero_of_balanced lowerFullSystem_wellStructured
  baseToFp)
open Polynomial

/-- The base field `Fp` inside `Fp3Model`. -/
local notation "ε" => Ix.Cert.MultiStark.K.embedHom

/-! ## The adapter from tables and balance -/

/-- **Tables and balance give the sharded lowered Aiur statement.** Let `w` be stage-1 tuples and
`t` base-field tables, one per pair of `shardPairs pre`, such that the tuples take the values of
the tables on the trace domain (`heval`), the fixed columns of the tables are the fixed traces
(`hfixcol`), every zero of the key vanishes on every row of the tables (`hzeros`), and the lookup
messages of the tuples with the claims and messages are `Balanced` (`hbal`). With the semantic
link between the key and the lowering, the trace heights and two-adicity, a single claim equal up
to trailing zeros to the encoded root, and the chip and boundary side conditions, the traces read
off the tables satisfy `LoweredSystemSatisfiedSharded`. -/
theorem loweredSystemSatisfiedSharded_of_tables
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {pre : BatchPreamble Goldilocks Digest}
    {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Aiur.Circuit.Message Fp)
    (hsem : KeyGraphSem sys (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout))
    (hfix : FixedTableSem sys T source callableId (lowerPlanFunctionsOrdered callableId plan).length
      (lowerFixedTables (F := Fp) fixedMaps logBlowup))
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
       2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    {claim : List Fp} (hclaims : batchClaimsFp pre = [claim])
    (htrim : trimZeros claim = trimZeros (encode callableId root))
    (henables : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (hboundary : ∀ t, msgLedger pre t ≠ 0 → t.head? = some (memsegTag : Fp))
    (w : Selection (K := Fp3Model) sys)
    (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks)
    (heval : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
        (w q.1 q.2.2 i).eval (GoldilocksExt3.starkModel.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
          GoldilocksExt3.starkModel.base.toModel (t q r i))
    (hfixcol : ∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
      ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
        ∀ i < (sys.circuits.getD q.2.2.1 default).preprocessedWidth,
          t q r i = ((fixedRows T q.2.2.1).getD r #[]).getD i 0)
    (hzeros : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ z ∈ (sys.circuits.getD q.2.2.1 default).graph.zeros,
        (sweep Goldilocks.toZMod (sys.circuits.getD q.2.2.1 default).graph.nodes
          (tableRow (sys.circuits.getD q.2.2.1 default) Goldilocks.toZMod
            (q.2.1.logDegrees.getD q.2.2.2 0) (t q) r)).getD z 0 = 0)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (batchItemsJ GoldilocksExt3.starkModel sys pre w)) :
    LoweredSystemSatisfiedSharded callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root (msgLedger pre)
      (shardTraces sys pre t (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
        segmented extDegree romLayout).length) := by
  set L := lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree
    romLayout with hL
  have hws : ∀ c ∈ L, c.WellStructured :=
    lowerFullSystem_wellStructured callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout
  /- The AIR. -/
  have hairOk : List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr) L
      (shardTraces sys pre t L.length) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [shardTraces], fun i h1 _ => ?_⟩
    simp only [List.get_eq_getElem, shardTraces, List.getElem_map, List.getElem_range]
    intro tr htr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
    obtain ⟨hqmem, hqci⟩ := List.mem_filter.mp hq
    have hci : q.2.2.1 = i := by simpa using hqci
    subst hci
    exact tableTrace_airSatisfied hsem hws h1 (htwo q hqmem) (t q)
      (fun r hr z hz => hzeros q hqmem r hr z hz)
  /- The fixed tables. -/
  have hlen : L.length = (lowerPlanFunctionsOrdered callableId plan).length +
      (lowerFixedTables (F := Fp) fixedMaps logBlowup).length +
      (lowerRomCircuitsWithLayout (F := Fp) romWidths segmented romLayout).length := by
    rw [hL, lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented extDegree
      romLayout]
    simp [Nat.add_assoc]
  have hfixed : FixedTablesValidSharded source callableId
      (lowerFixedTables (F := Fp) fixedMaps logBlowup)
      (tblShardsOf callableId plan fixedMaps logBlowup (shardTraces sys pre t L.length)) := by
    unfold FixedTablesValidSharded tblShardsOf
    rw [List.forall₂_iff_get]
    refine ⟨by simp [shardTraces, hlen]; omega, fun i h1 _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_drop, shardTraces,
      List.getElem_map, List.getElem_range]
    intro tr htr hpos
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
    obtain ⟨hqmem, hqci⟩ := List.mem_filter.mp hq
    have hci : q.2.2.1 = (lowerPlanFunctionsOrdered callableId plan).length + i := by
      simpa using hqci
    obtain ⟨hsome, hph, H⟩ := hfix i h1 hpos
    rw [← hci] at hsome hph H ⊢
    have hheight : 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
      (hheights q hqmem).resolve_left (by omega)
    refine H _ hheight (fun r hr => funext fun j => ?_)
    unfold fixedRowFp
    by_cases hj : j < (sys.circuits.getD q.2.2.1 default).preprocessedWidth
    · rw [tableTrace_prepRow_lt hj, ite_eq_left hj, hfixcol q hqmem hsome r hr j hj]
    · rw [tableTrace_prepRow_ge hj, ite_eq_right hj]
  /- The ledger. -/
  let tr : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → CircuitTrace Fp := fun q =>
    tableTrace (sys.circuits.getD q.2.2.1 default) (q.2.1.logDegrees.getD q.2.2.2 0) (t q)
  let stageBase : List (Fp × List Fp) := (shardPairs pre).flatMap fun q =>
    if hq : q.2.2.1 < L.length then compiledCircuitItems (L[q.2.2.1]'hq) (tr q) else []
  let allBase : List (Fp × List Fp) := ((1 : Fp), claim) :: (stageBase ++ msgItemsFp pre)
  have hstagePerm : ((shardPairs pre).flatMap fun q =>
      stage1Items GoldilocksExt3.starkModel sys q.2.1 q.2.2 (w q.1 q.2.2)).Perm
      (stageBase.map fun it => (ε it.1, it.2.map ε)) := by
    simp only [stageBase, List.map_flatMap]
    refine List.Perm.flatMap_left _ fun q hq => ?_
    by_cases hci : q.2.2.1 < L.length
    · rw [dite_eq_left hci]
      exact stage1Items_perm hsem hws q.2.1 q.2.2 hci (htwo q hq) (w q.1 q.2.2) (t q)
        (heval q hq)
    · rw [dite_eq_right hci, List.map_nil]
      have hsz : sys.circuits.size ≤ q.2.2.1 := by rw [hsem.size_eq]; omega
      have hdef : sys.circuits.getD q.2.2.1 default = default := by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsz, Option.getD_none]
      have hlk : (sys.circuits.getD q.2.2.1 default).graph.lookups = #[] := by
        rw [hdef]; rfl
      unfold stage1Items colsItems circuitItems
      simp only [hlk]
      simp
  have hbalBase : Cryptix.CertiFRI.Stark.Model.Balanced
      (allBase.map fun it => (ε it.1, it.2.map ε)) := by
    refine balanced_of_perm ?_ hbal
    refine (batchItemsJ_perm pre w).trans ?_
    rw [claimItems_all, hclaims, msgItems_eq]
    simp only [allBase, List.map_cons, List.map_append, map_one, List.map_nil, List.cons_append,
      List.nil_append]
    exact List.Perm.cons _ (hstagePerm.append_right _)
  have htrim0 := trimmed_ledger_zero_of_balanced ε allBase hbalBase
  have hstageLedger : itemsLedger stageBase =
      (List.zipWith shardedLedger L (shardTraces sys pre t L.length)).sum := by
    let G : ℕ → ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → Ledger Fp := fun ci q =>
      if hci : ci < L.length then
        circuitLedger (L[ci]'hci)
          (tableTrace (sys.circuits.getD ci default) (q.2.1.logDegrees.getD q.2.2.2 0) (t q))
      else 0
    have h1 : itemsLedger stageBase =
        ((shardPairs pre).map fun q => if q.2.2.1 < L.length then G q.2.2.1 q else 0).sum := by
      simp only [stageBase, itemsLedger_flatMap]
      congr 1
      apply List.map_congr_left
      intro q _
      by_cases hci : q.2.2.1 < L.length
      · simp only [dite_eq_left hci, ite_eq_left hci, G]
        exact itemsLedger_compiledCircuitItems _ _
      · simp only [dite_eq_right hci, ite_eq_right hci, itemsLedger_nil]
    have h2 : (List.zipWith shardedLedger L (shardTraces sys pre t L.length)).sum =
        ((List.range L.length).map fun ci =>
          (((shardPairs pre).filter fun q => q.2.2.1 == ci).map (G ci)).sum).sum := by
      congr 1
      apply List.ext_getElem
      · simp [shardTraces]
      · intro i _ hi2
        have hi : i < L.length := by simpa using hi2
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, shardTraces,
          shardedLedger, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q _
        simp only [Function.comp_apply, G, dite_eq_left hi]
    rw [h1, h2]
    exact sum_regroup (fun q => q.2.2.1) L.length G (shardPairs pre)
  have hallLedger : itemsLedger allBase =
      Finsupp.single claim 1 + (itemsLedger stageBase + msgLedger pre) := by
    simp only [allBase, itemsLedger_cons, itemsLedger_append, msgLedger]
  refine ⟨hairOk, hfixed, henables, hboundary, ?_⟩
  rw [hallLedger, hstageLedger, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, htrim] at htrim0
  show Finsupp.mapDomain trimZeros
    ((List.zipWith shardedLedger L (shardTraces sys pre t L.length)).sum +
      Finsupp.single (encode callableId root) 1 + msgLedger pre) = 0
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  convert htrim0 using 1
  abel

/-! ## One shard -/

/-- A pair of the batch of one header `hdr` is `(0, hdr, (c, i))` with `c` the `i`-th active
circuit of `hdr`. -/
theorem mem_shardPairs_of_one {pre : BatchPreamble Goldilocks Digest}
    {hdr : ShardHeader Goldilocks Digest} (hpre : pre.headers = #[hdr])
    {q : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ)} (hq : q ∈ shardPairs pre) :
    ∃ i : Fin (activeIndices hdr.active).length,
      q = (0, hdr, ((activeIndices hdr.active)[i], i.val)) := by
  have hsp : shardPairs pre = (activeIndices hdr.active).zipIdx.map fun p => (0, hdr, p) := by
    simp [shardPairs, hpre]
  rw [hsp, List.mem_map] at hq
  obtain ⟨⟨c, n⟩, hp, rfl⟩ := hq
  rw [List.mem_zipIdx_iff_getElem?] at hp
  have hn : n < (activeIndices hdr.active).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hp
    simp at hp
  refine ⟨⟨n, hn⟩, ?_⟩
  rw [List.getElem?_eq_getElem hn, Option.some.injEq] at hp
  simp [hp]

/-- The tables of the pairs of a one-header batch: the table `t i` of the `i`-th active circuit
at the pair `(_, _, (_, i))`. -/
def oneShardTables {hdr : ShardHeader Goldilocks Digest}
    (t : Fin (activeIndices hdr.active).length → ℕ → ℕ → Goldilocks) :
    ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks :=
  fun q => if h : q.2.2.2 < (activeIndices hdr.active).length then t ⟨q.2.2.2, h⟩ else fun _ _ => 0

theorem oneShardTables_pair {hdr : ShardHeader Goldilocks Digest}
    (t : Fin (activeIndices hdr.active).length → ℕ → ℕ → Goldilocks)
    (i : Fin (activeIndices hdr.active).length) (h : ℕ) :
    oneShardTables t (h, hdr, ((activeIndices hdr.active)[i], i.val)) = t i := by
  simp [oneShardTables, i.isLt]

theorem tableRowZk_eq {R : Type} [CommRing R] (c : Cryptix.CertiFRI.Stark.Circuit Goldilocks)
    (ι : Goldilocks → R) (k : ℕ) (tt : ℕ → ℕ → Goldilocks) (r : ℕ) :
    tableRowZk c ι k tt r = tableRow c ι k tt r := rfl

/-! ## The hiding adapter -/

/-- **An accepted hiding one-shard proof satisfies the sharded lowered Aiur system.** The
hypotheses and conclusion of `loweredSystemSatisfiedSharded_of_fieldPlainBase`, with CertiFRI's
hiding one-shard statement `OneShardStatementHoldsFieldPlainFixedBaseZk` in place of the batch
statement. The tuples are the stage-1 projections of the one-shard family `oneShardTuple`, the
tables are re-indexed by `oneShardTables`, and balance is `FieldWitnessZk.balanced`. -/
theorem loweredSystemSatisfiedSharded_of_fieldPlainFixedBaseZk
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Aiur.Circuit.Message Fp)
    (hsem : KeyGraphSem sys (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout))
    (hfix : FixedTableSem sys T source callableId (lowerPlanFunctionsOrdered callableId plan).length
      (lowerFixedTables (F := Fp) fixedMaps logBlowup))
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
       2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    {claim : List Fp} (hclaims : batchClaimsFp pre = [claim])
    (htrim : trimZeros claim = trimZeros (encode callableId root))
    (henables : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (hboundary : ∀ t, msgLedger pre t ≠ 0 → t.head? = some (memsegTag : Fp))
    (h : OneShardStatementHoldsFieldPlainFixedBaseZk GoldilocksExt3.starkModel sys T
      Goldilocks.toZMod B pre) :
    ∃ t, LoweredSystemSatisfiedSharded callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root (msgLedger pre)
      (shardTraces sys pre t (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
        segmented extDegree romLayout).length) := by
  obtain ⟨hdr, hpre, V, t, -, -, hW, hT, hFT⟩ := h
  obtain ⟨-, heval, hzeros⟩ := hT
  refine ⟨oneShardTables t, loweredSystemSatisfiedSharded_of_tables callableId plan fixedMaps
    romWidths logBlowup segmented extDegree romLayout root hsem hfix hheights htwo hclaims htrim
    henables hboundary (fun h p => projTuple1 _ (oneShardTuple sys hdr V h p)) (oneShardTables t)
    ?_ ?_ ?_ (hW.balanced hpre)⟩
  · intro q hq r hr j
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre hq
    simp only [oneShardTables_pair, oneShardTuple_pair]
    exact heval i r hr j
  · intro q hq hsome r hr j hj
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre hq
    simp only [oneShardTables_pair]
    exact hFT i hsome r hr j hj
  · intro q hq r hr z hz
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre hq
    simp only [oneShardTables_pair]
    exact hzeros i r hr z hz

end Ix.Cert.IxVMBridge
